module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2501_17098.Preliminaries
public import Papers.arxiv_2501_17098.GoodMeasures
public import Papers.arxiv_2501_17098.Ultrahomogeneous
public import Papers.arxiv_2501_17098.GoodMeasureHelpers

import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Topology.Baire.KuratowskiUlam

/-!
# Examples of Non-Maximal Ultrahomogeneous Measures and Generic Conjugacy Classes

This module formalizes Examples 3.5 and 3.6 of Section 3 (`\label{sec:good-ultra}`, lines
359–399) of Doucha, Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`); Proposition 3.7
(`\label{pro:PN-generic-measure}`) is formalized in
`Papers.«arxiv-2501.17098».GenericGoodMeasures`:

1. **Example 3.5 (`\label{exm:non-good-ultra}`)**:
   - `triadicValues` ($V_1 = [0, 1] \cap \mathbb{Z}[1/3]$) and `irrationalRotValues α`
     ($V_2 = \{0, 1\} \cup ([0, 1] \cap (\mathbb{Z}\alpha + \mathbb{Z}))$ for irrational $\alpha$)
     are group-like sets (`isGroupLike_triadicValues`, `isGroupLike_irrationalRotValues`).
   - `triadicIrrationalMixMeasure`: convex combination $\mu = \frac{1}{3}\mu'_1 + \frac{2}{3}\mu'_2$
     on the two clopen halves of $2^{\mathbb{N}}$, which is full and ultrahomogeneous but neither
     maximal nor good (`example_nonGood_ultrahomogeneous`), and whose nontrivial automorphism group
     leaves the two clopen halves invariant (`example_nonGood_ultrahomogeneous_not_transitive`).
2. **Example 3.6 (`\label{exm:PN-homo-bad}`)**:
   - `exists_clopen_injective_rat_measure`: inductive construction of a full nonatomic Borel
     probability measure $\mu$ on $2^{\mathbb{N}}$ that is rational-valued and injective on clopen
     sets.
   - `example_ultrahomogeneous_trivial_homeo`: any such measure is ultrahomogeneous with trivial
     automorphism group $\mathrm{Homeo}(2^{\mathbb{N}}, \mu) = \{1\}$, and is neither maximal nor
     good.
-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

/-! ### 1. Example 3.5: Non-Maximal Ultrahomogeneous Measures (`\label{exm:non-good-ultra}`) -/

section Example35

/-- The group-like set $V_1 = [0, 1] \cap \mathbb{Z}[1/3]$ of $3$-adic rationals in $[0, 1]$
(`Example 3.5`, `\label{exm:non-good-ultra}`). -/
def triadicValues : Set ℝ :=
  { r : ℝ | r ∈ Icc 0 1 ∧ ∃ k n : ℕ, r = (k : ℝ) / (3 : ℝ) ^ n }

private def triadicSubgroup : AddSubgroup ℝ where
  carrier := { x : ℝ | ∃ (z : ℤ) (n : ℕ), x = (z : ℝ) / (3 : ℝ) ^ n }
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨z₁, n₁, rfl⟩ ⟨z₂, n₂, rfl⟩
    refine ⟨z₁ * (3 : ℤ) ^ n₂ + z₂ * (3 : ℤ) ^ n₁, n₁ + n₂, ?_⟩
    push_cast
    rw [pow_add]
    have h1 : (3 : ℝ) ^ n₁ ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (3 : ℝ) ^ n₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  neg_mem' := by
    rintro _ ⟨z, n, rfl⟩
    refine ⟨-z, n, ?_⟩
    push_cast
    ring

/-- `triadicValues` ($V_1 = [0, 1] \cap \mathbb{Z}[1/3]$) is a group-like set (`Example 3.5`). -/
theorem isGroupLike_triadicValues : IsGroupLike triadicValues := by
  refine ⟨⟨⟨le_rfl, zero_le_one⟩, 0, 0, by simp⟩,
    ⟨⟨zero_le_one, le_rfl⟩, 1, 0, by simp⟩,
    fun _ hx ↦ hx.1, ?_, ?_, triadicSubgroup, ?_⟩
  · have hsub : triadicValues ⊆ Set.range (fun p : ℕ × ℕ ↦ (p.1 : ℝ) / (3 : ℝ) ^ p.2) := by
      rintro _ ⟨_, k, n, rfl⟩
      exact ⟨(k, n), rfl⟩
    exact (Set.countable_range _).mono hsub
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (1 : ℝ) / (3 : ℝ) ^ n)
      (fun m n hmn ↦ ?_) (fun n ↦ ?_)
    · have hpow : (3 : ℝ) ^ m = (3 : ℝ) ^ n := by
        have hm : (3 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
        have hn : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp at hmn
        exact hmn.symm
      exact StrictMono.injective (fun a b hab ↦ pow_lt_pow_right₀ (by norm_num) hab) hpow
    · refine ⟨⟨by positivity, ?_⟩, 1, n, by simp⟩
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  · ext r
    simp only [triadicValues, mem_ofPred_eq, mem_inter_iff, triadicSubgroup]
    refine ⟨fun ⟨hr, k, n, hk⟩ ↦ ⟨hr, (k : ℤ), n, by simpa using hk⟩, ?_⟩
    rintro ⟨hr, z, n, hz⟩
    have hz_nonneg : 0 ≤ z := by
      have hpos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
      have h1 : (0 : ℝ) ≤ (z : ℝ) := by
        have := mul_nonneg hr.1 hpos.le
        rwa [hz, div_mul_cancel₀ _ hpos.ne'] at this
      exact_mod_cast h1
    refine ⟨hr, z.toNat, n, ?_⟩
    have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz_nonneg]
    rw [hcast]
    exact hz

/-- The group-like set $V_2 = \{0, 1\} \cup ([0, 1] \cap (\mathbb{Z}\alpha + \mathbb{Z}))$ of
irrational rotation values (`Example 3.5`, `\label{exm:non-good-ultra}`). -/
def irrationalRotValues (α : ℝ) : Set ℝ :=
  {0, 1} ∪ (Icc 0 1 ∩ { x : ℝ | ∃ n m : ℤ, x = (n : ℝ) * α + (m : ℝ) })

private def irrationalRotSubgroup (α : ℝ) : AddSubgroup ℝ where
  carrier := { x : ℝ | ∃ n m : ℤ, x = (n : ℝ) * α + (m : ℝ) }
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n₁, m₁, rfl⟩ ⟨n₂, m₂, rfl⟩
    refine ⟨n₁ + n₂, m₁ + m₂, ?_⟩
    push_cast
    ring
  neg_mem' := by
    rintro _ ⟨n, m, rfl⟩
    refine ⟨-n, -m, ?_⟩
    push_cast
    ring

/-- For every irrational `α : ℝ`, `irrationalRotValues α` is a group-like set (`Example 3.5`). -/
theorem isGroupLike_irrationalRotValues {α : ℝ} (hα : Irrational α) :
    IsGroupLike (irrationalRotValues α) := by
  have heq_inter : irrationalRotValues α = Icc 0 1 ∩ (irrationalRotSubgroup α : Set ℝ) := by
    ext x
    simp only [irrationalRotValues, mem_union, mem_insert_iff, mem_singleton_iff, mem_inter_iff,
      mem_ofPred_eq, SetLike.mem_coe, irrationalRotSubgroup]
    refine ⟨?_, fun hx ↦ Or.inr hx⟩
    rintro ((rfl | rfl) | hx)
    · exact ⟨⟨le_rfl, zero_le_one⟩, 0, 0, by simp⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, 0, 1, by simp⟩
    · exact hx
  refine ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), ?_, ?_, ?_, irrationalRotSubgroup α, heq_inter⟩
  · rw [heq_inter]
    exact inter_subset_left
  · rw [heq_inter]
    have hsub : Icc 0 1 ∩ (irrationalRotSubgroup α : Set ℝ) ⊆
        Set.range (fun p : ℤ × ℤ ↦ (p.1 : ℝ) * α + (p.2 : ℝ)) := by
      rintro _ ⟨_, n, m, rfl⟩
      exact ⟨(n, m), rfl⟩
    exact (Set.countable_range _).mono hsub
  · rw [heq_inter]
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ ↦ Int.fract ((n : ℝ) * α))
      (fun n₁ n₂ hfn ↦ ?_) (fun n ↦ ?_)
    · by_contra hne
      have hdiff : ((n₁ - n₂ : ℤ) : ℝ) * α = ((⌊(n₁ : ℝ) * α⌋ - ⌊(n₂ : ℝ) * α⌋ : ℤ) : ℝ) := by
        simp only [Int.fract] at hfn
        push_cast
        linarith
      have hne0 : ((n₁ - n₂ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
      refine (irrational_iff_ne_rational α).mp hα
        (⌊(n₁ : ℝ) * α⌋ - ⌊(n₂ : ℝ) * α⌋) (n₁ - n₂) (sub_ne_zero.mpr hne) ?_
      rw [eq_div_iff hne0, mul_comm α, hdiff]
    · refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, n, -⌊(n : ℝ) * α⌋, ?_⟩
      simp [Int.fract, sub_eq_add_neg]

/-- Prepending `false` at coordinate `0` on `CantorSpace`. -/
def shiftFalse (x : CantorSpace) : CantorSpace := fun n ↦ if n = 0 then false else x (n - 1)

/-- Prepending `true` at coordinate `0` on `CantorSpace`. -/
def shiftTrue (x : CantorSpace) : CantorSpace := fun n ↦ if n = 0 then true else x (n - 1)

private def unconsCantor (x : CantorSpace) : CantorSpace :=
  fun n ↦ x (n + 1)

private lemma continuous_shiftFalse : Continuous shiftFalse :=
  continuous_pi fun n ↦ by cases n <;> [exact continuous_const; exact continuous_apply _]

private lemma continuous_shiftTrue : Continuous shiftTrue :=
  continuous_pi fun n ↦ by cases n <;> [exact continuous_const; exact continuous_apply _]

private lemma continuous_unconsCantor : Continuous unconsCantor :=
  continuous_pi fun n ↦ continuous_apply (n + 1)

/-- Convex combination $\mu = \frac{1}{3}\mu'_1 + \frac{2}{3}\mu'_2$ supported on the two clopen
halves $\{x \mid x(0) = \mathrm{false}\}$ and $\{x \mid x(0) = \mathrm{true}\}$ of $2^{\mathbb{N}}$
(`Example 3.5`, `\label{exm:non-good-ultra}`). -/
noncomputable def triadicIrrationalMixMeasure
    (μ'₁ μ'₂ : ProbabilityMeasure CantorSpace) : ProbabilityMeasure CantorSpace :=
  let M : Measure CantorSpace :=
    (ENNReal.ofReal (1 / 3) • (μ'₁ : Measure CantorSpace).map shiftFalse) +
      (ENNReal.ofReal (2 / 3) • (μ'₂ : Measure CantorSpace).map shiftTrue)
  have hM : IsProbabilityMeasure M := ⟨by
    dsimp only [M]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply continuous_shiftFalse.measurable MeasurableSet.univ,
      Measure.map_apply continuous_shiftTrue.measurable MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  @Measure.toProbabilityMeasure CantorSpace _ M hM

private lemma clopenMeas_triadicIrrationalMixMeasure
    (μ'₁ μ'₂ : ProbabilityMeasure CantorSpace) (U : TopologicalSpace.Clopens CantorSpace) :
    clopenMeas (triadicIrrationalMixMeasure μ'₁ μ'₂) U =
      (1 / 3 : ℝ) * clopenMeas μ'₁ (pullClopenCont continuous_shiftFalse U) +
        (2 / 3 : ℝ) * clopenMeas μ'₂ (pullClopenCont continuous_shiftTrue U) := by
  have hcoe : ((triadicIrrationalMixMeasure μ'₁ μ'₂ (U : Set CantorSpace) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (1 / 3) * (μ'₁ : Measure CantorSpace) (shiftFalse ⁻¹' (U : Set CantorSpace)) +
        ENNReal.ofReal (2 / 3) *
          (μ'₂ : Measure CantorSpace) (shiftTrue ⁻¹' (U : Set CantorSpace)) := by
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    simp only [triadicIrrationalMixMeasure, Measure.coe_toProbabilityMeasure, add_apply,
      smul_apply, smul_eq_mul,
      Measure.map_apply continuous_shiftFalse.measurable U.isClopen.isClosed.measurableSet,
      Measure.map_apply continuous_shiftTrue.measurable U.isClopen.isClosed.measurableSet]
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hcoe
  have hreal := congrArg ENNReal.toReal hcoe
  rw [ENNReal.coe_toReal,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hreal
  exact hreal

private lemma triadic_irrational_mix_inj {α : ℝ} (hα : Irrational α)
    {r₁ r₁' r₂ r₂' : ℝ}
    (hr₁ : r₁ ∈ triadicValues) (hr₁' : r₁' ∈ triadicValues)
    (hr₂ : r₂ ∈ irrationalRotValues α) (hr₂' : r₂' ∈ irrationalRotValues α)
    (heq : (1 / 3 : ℝ) * r₁ + (2 / 3 : ℝ) * r₂ = (1 / 3 : ℝ) * r₁' + (2 / 3 : ℝ) * r₂') :
    r₁ = r₁' ∧ r₂ = r₂' := by
  have hrot_form : ∀ x ∈ irrationalRotValues α, ∃ a b : ℤ, x = (a : ℝ) * α + (b : ℝ) := by
    rintro x ((rfl | rfl) | ⟨_, a, b, rfl⟩)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨a, b, rfl⟩
  obtain ⟨k₁, n₁, hk₁⟩ := hr₁.2
  obtain ⟨k₁', n₁', hk₁'⟩ := hr₁'.2
  obtain ⟨a, b, ha⟩ := hrot_form r₂ hr₂
  obtain ⟨a', b', ha'⟩ := hrot_form r₂' hr₂'
  have ha_eq : a = a' := by
    by_contra hne
    have hdiff : ((a - a' : ℤ) : ℝ) * (2 * (3 : ℝ) ^ (n₁ + n₁')) * α =
        ((k₁' : ℤ) * (3 : ℤ) ^ n₁ - (k₁ : ℤ) * (3 : ℤ) ^ n₁' +
          2 * (b' - b) * (3 : ℤ) ^ (n₁ + n₁') : ℤ) := by
      have h1 : (3 : ℝ) ^ n₁ ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2 : (3 : ℝ) ^ n₁' ≠ 0 := pow_ne_zero _ (by norm_num)
      have hlin : 2 * ((a : ℝ) - a') * α = r₁' - r₁ + 2 * ((b' : ℝ) - b) := by
        rw [ha, ha'] at heq
        linarith
      rw [hk₁, hk₁'] at hlin
      push_cast
      rw [pow_add]
      calc ((a : ℝ) - a') * (2 * ((3 : ℝ) ^ n₁ * (3 : ℝ) ^ n₁')) * α
          = (2 * ((a : ℝ) - a') * α) * ((3 : ℝ) ^ n₁ * (3 : ℝ) ^ n₁') := by ring
        _ = ((k₁' : ℝ) / (3 : ℝ) ^ n₁' - (k₁ : ℝ) / (3 : ℝ) ^ n₁ +
              2 * ((b' : ℝ) - b)) * ((3 : ℝ) ^ n₁ * (3 : ℝ) ^ n₁') := by rw [hlin]
        _ = (k₁' : ℝ) * (3 : ℝ) ^ n₁ - (k₁ : ℝ) * (3 : ℝ) ^ n₁' +
              2 * ((b' : ℝ) - b) * ((3 : ℝ) ^ n₁ * (3 : ℝ) ^ n₁') := by field_simp
    let den : ℤ := (a - a') * (2 * (3 : ℤ) ^ (n₁ + n₁'))
    have hden_ne : den ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hne) (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
    refine (irrational_iff_ne_rational α).mp hα
      ((k₁' : ℤ) * (3 : ℤ) ^ n₁ - (k₁ : ℤ) * (3 : ℤ) ^ n₁' +
        2 * (b' - b) * (3 : ℤ) ^ (n₁ + n₁')) den hden_ne ?_
    have hden_cast : (den : ℝ) = ((a - a' : ℤ) : ℝ) * (2 * (3 : ℝ) ^ (n₁ + n₁')) := by
      dsimp only [den]; push_cast; rfl
    rw [eq_div_iff (Int.cast_ne_zero.mpr hden_ne), hden_cast, mul_comm α, hdiff]
  subst ha_eq
  have hb_eq : b = b' := by
    have hlin : r₁ - r₁' = 2 * ((b' - b : ℤ) : ℝ) := by
      rw [ha, ha'] at heq; push_cast; linarith
    have hlo : (-2 : ℝ) < 2 * ((b' - b : ℤ) : ℝ) := by linarith [hr₁.1.1, hr₁'.1.2]
    have hhi : 2 * ((b' - b : ℤ) : ℝ) < 2 := by linarith [hr₁.1.2, hr₁'.1.1]
    have hlo_z : (-2 : ℤ) < 2 * (b' - b) := by exact_mod_cast hlo
    have hhi_z : 2 * (b' - b) < 2 := by exact_mod_cast hhi
    omega
  subst hb_eq
  have hr₂_eq : r₂ = r₂' := ha.trans ha'.symm
  exact ⟨by linarith, hr₂_eq⟩

private noncomputable def halfRestrictionPartition
    (shift : CantorSpace → CantorSpace) (hshift : Continuous shift)
    (P : ClopenPartition) : ClopenPartition where
  cells := by
    classical
    exact (P.cells.image (pullClopenCont hshift)).filter
      (fun c ↦ (c : Set CantorSpace).Nonempty)
  nonempty_cells := by
    classical
    intro _ hc; exact (Finset.mem_filter.mp hc).2
  pairwiseDisjoint := by
    classical
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc₁).1
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc₂).1
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg (pullClopenCont hshift) h)
    exact (P.pairwiseDisjoint hp₁ hp₂ hpne).preimage shift
  iUnion_eq_univ := by
    classical
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, mem_iUnion, exists_prop, mem_univ, iff_true]
    obtain ⟨p, hyp, -⟩ := P.existsUnique_mem (shift y)
    exact ⟨pullClopenCont hshift p.1, ⟨⟨p.1, p.2, rfl⟩, ⟨y, hyp⟩⟩, hyp⟩

private lemma shiftFalse_unconsCantor {x : CantorSpace} (hx0 : x 0 = false) :
    shiftFalse (unconsCantor x) = x := by
  ext n; cases n <;> simp [shiftFalse, unconsCantor, hx0]

private lemma shiftTrue_unconsCantor {x : CantorSpace} (hx0 : x 0 = true) :
    shiftTrue (unconsCantor x) = x := by
  ext n; cases n <;> simp [shiftTrue, unconsCantor, hx0]

private def glueHalfFun (g₁ g₂ : CantorSpace → CantorSpace) (x : CantorSpace) : CantorSpace :=
  if x 0 = false then shiftFalse (g₁ (unconsCantor x)) else shiftTrue (g₂ (unconsCantor x))

private lemma continuous_glueHalfFun {g₁ g₂ : CantorSpace → CantorSpace}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) : Continuous (glueHalfFun g₁ g₂) := by
  refine Continuous.if (fun x hx ↦ ?_)
    (continuous_shiftFalse.comp (hg₁.comp continuous_unconsCantor))
    (continuous_shiftTrue.comp (hg₂.comp continuous_unconsCantor))
  have hcl : IsClopen { x : CantorSpace | x 0 = false } :=
    (isClopen_discrete {false}).preimage (continuous_apply 0)
  rw [hcl.frontier_eq] at hx
  exact False.elim hx

private lemma glueHalfFun_shiftFalse (g₁ g₂ : CantorSpace → CantorSpace) (y : CantorSpace) :
    glueHalfFun g₁ g₂ (shiftFalse y) = shiftFalse (g₁ y) := by
  have hun : unconsCantor (shiftFalse y) = y := by ext n; simp [unconsCantor, shiftFalse]
  simp [glueHalfFun, shiftFalse, hun]

private lemma glueHalfFun_shiftTrue (g₁ g₂ : CantorSpace → CantorSpace) (y : CantorSpace) :
    glueHalfFun g₁ g₂ (shiftTrue y) = shiftTrue (g₂ y) := by
  have hun : unconsCantor (shiftTrue y) = y := by ext n; simp [unconsCantor, shiftTrue]
  simp [glueHalfFun, shiftTrue, hun]

private lemma glueHalfFun_comp {g₁ g₂ g₁' g₂' : CantorSpace → CantorSpace}
    (hg₁ : ∀ y, g₁' (g₁ y) = y) (hg₂ : ∀ y, g₂' (g₂ y) = y) (x : CantorSpace) :
    glueHalfFun g₁' g₂' (glueHalfFun g₁ g₂ x) = x := by
  cases hx0 : x 0 with
  | false =>
    have h1 : glueHalfFun g₁ g₂ x = shiftFalse (g₁ (unconsCantor x)) := by simp [glueHalfFun, hx0]
    rw [h1, glueHalfFun_shiftFalse, hg₁, shiftFalse_unconsCantor hx0]
  | true =>
    have h1 : glueHalfFun g₁ g₂ x = shiftTrue (g₂ (unconsCantor x)) := by simp [glueHalfFun, hx0]
    rw [h1, glueHalfFun_shiftTrue, hg₂, shiftTrue_unconsCantor hx0]

private def glueHalfHomeo (g₁ g₂ : CantorSpace ≃ₜ CantorSpace) : CantorSpace ≃ₜ CantorSpace where
  toFun := glueHalfFun g₁ g₂
  invFun := glueHalfFun g₁.symm g₂.symm
  left_inv := glueHalfFun_comp g₁.symm_apply_apply g₂.symm_apply_apply
  right_inv := glueHalfFun_comp g₁.apply_symm_apply g₂.apply_symm_apply
  continuous_toFun := continuous_glueHalfFun g₁.continuous g₂.continuous
  continuous_invFun := continuous_glueHalfFun g₁.symm.continuous g₂.symm.continuous

private lemma glueHalfHomeo_mem_measurePreservingHomeo
    {μ'₁ μ'₂ : ProbabilityMeasure CantorSpace}
    (φ₁ : MeasurePreservingHomeo μ'₁) (φ₂ : MeasurePreservingHomeo μ'₂) :
    glueHalfHomeo φ₁.1 φ₂.1 ∈
      MeasurePreservingHomeo (triadicIrrationalMixMeasure μ'₁ μ'₂) := by
  let φ := glueHalfHomeo φ₁.1 φ₂.1
  rw [mem_measurePreservingHomeo_iff_forall_clopens]
  intro U
  have hpre1 : pullClopenCont continuous_shiftFalse (pullClopenCont φ.continuous U) =
      pullClopenCont φ₁.1.continuous (pullClopenCont continuous_shiftFalse U) := by
    apply TopologicalSpace.Clopens.ext; ext y
    change φ (shiftFalse y) ∈ (U : Set CantorSpace) ↔ φ₁.1 y ∈ shiftFalse ⁻¹' (U : Set CantorSpace)
    simp [φ, glueHalfHomeo, glueHalfFun_shiftFalse]
  have hpre2 : pullClopenCont continuous_shiftTrue (pullClopenCont φ.continuous U) =
      pullClopenCont φ₂.1.continuous (pullClopenCont continuous_shiftTrue U) := by
    apply TopologicalSpace.Clopens.ext; ext y
    change φ (shiftTrue y) ∈ (U : Set CantorSpace) ↔ φ₂.1 y ∈ shiftTrue ⁻¹' (U : Set CantorSpace)
    simp [φ, glueHalfHomeo, glueHalfFun_shiftTrue]
  have hm1 : clopenMeas μ'₁
      (pullClopenCont φ₁.1.continuous (pullClopenCont continuous_shiftFalse U)) =
      clopenMeas μ'₁ (pullClopenCont continuous_shiftFalse U) := by
    have h := (mem_measurePreservingHomeo_iff_forall_clopens.mp φ₁.2)
      (pullClopenCont continuous_shiftFalse U)
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_inj] at h
    exact congrArg NNReal.toReal h
  have hm2 : clopenMeas μ'₂
      (pullClopenCont φ₂.1.continuous (pullClopenCont continuous_shiftTrue U)) =
      clopenMeas μ'₂ (pullClopenCont continuous_shiftTrue U) := by
    have h := (mem_measurePreservingHomeo_iff_forall_clopens.mp φ₂.2)
      (pullClopenCont continuous_shiftTrue U)
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_inj] at h
    exact congrArg NNReal.toReal h
  have htot : clopenMeas (triadicIrrationalMixMeasure μ'₁ μ'₂)
      (pullClopenCont φ.continuous U) =
      clopenMeas (triadicIrrationalMixMeasure μ'₁ μ'₂) U := by
    rw [clopenMeas_triadicIrrationalMixMeasure, clopenMeas_triadicIrrationalMixMeasure,
      hpre1, hpre2, hm1, hm2]
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact congrArg ENNReal.ofNNReal (NNReal.coe_injective htot)

private lemma clopenMeas_mix_halfFalse (μ'₁ μ'₂ : ProbabilityMeasure CantorSpace) :
    clopenMeas (triadicIrrationalMixMeasure μ'₁ μ'₂) (prefixClopen 0 (fun _ ↦ false)) =
      1 / 3 := by
  let C₁ : TopologicalSpace.Clopens CantorSpace := prefixClopen 0 (fun _ ↦ false)
  have hC₁_1 : pullClopenCont continuous_shiftFalse C₁ = ⊤ := by
    apply TopologicalSpace.Clopens.ext; ext y
    change shiftFalse y ∈ (prefixClopen 0 (fun _ ↦ false) : Set CantorSpace) ↔ True
    rw [mem_prefixClopen_iff]; simp [shiftFalse]
  have hC₁_2 : pullClopenCont continuous_shiftTrue C₁ = ⊥ := by
    apply TopologicalSpace.Clopens.ext; ext y
    change shiftTrue y ∈ (prefixClopen 0 (fun _ ↦ false) : Set CantorSpace) ↔ False
    rw [mem_prefixClopen_iff]; simp [shiftTrue]
  rw [clopenMeas_triadicIrrationalMixMeasure, hC₁_1, hC₁_2, clopenMeas_top, clopenMeas_bot]
  ring

/-- **Example 3.5** (`\label{exm:non-good-ultra}`): For any irrational $\alpha$ and good measures
$\mu'_1, \mu'_2$ with clopen values sets $V_1$ (`triadicValues`) and $V_2$
(`irrationalRotValues α`), the mixture $\mu = \frac{1}{3}\mu'_1 + \frac{2}{3}\mu'_2$ on the two
clopen halves of $2^{\mathbb{N}}$ is full and ultrahomogeneous, yet neither maximal nor good. -/
theorem example_nonGood_ultrahomogeneous {α : ℝ} (hα : Irrational α)
    {μ'₁ μ'₂ : ProbabilityMeasure CantorSpace}
    (hμ'₁ : IsGoodMeasure μ'₁) (hμ'₂ : IsGoodMeasure μ'₂)
    (hV₁ : clopenValuesSet μ'₁ = triadicValues)
    (hV₂ : clopenValuesSet μ'₂ = irrationalRotValues α) :
    Measure.IsOpenPosMeasure
      ((triadicIrrationalMixMeasure μ'₁ μ'₂ : ProbabilityMeasure CantorSpace) :
        Measure CantorSpace) ∧
      IsUltrahomogeneousMeasure (triadicIrrationalMixMeasure μ'₁ μ'₂) ∧
      ¬ IsMaximalMeasure (triadicIrrationalMixMeasure μ'₁ μ'₂) ∧
      ¬ IsGoodMeasure (triadicIrrationalMixMeasure μ'₁ μ'₂) := by
  classical
  let μ := triadicIrrationalMixMeasure μ'₁ μ'₂
  have hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace) := by
    refine ⟨fun U hUo ⟨x, hxU⟩ ↦ ?_⟩
    obtain ⟨n, hcyl⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen hUo hxU
    let w : List Bool := List.ofFn fun i : Fin n ↦ x (i.1 + 1)
    have hcyl_half : ∀ (b : Bool) (shift : CantorSpace → CantorSpace),
        (∀ y, shift y 0 = b) → (∀ y k, shift y (k + 1) = y k) → x 0 = b →
        (shift ⁻¹' U).Nonempty := by
      intro b shift hs0 hsk hx0
      refine (PiNat.wordCylinder_nonempty w).mono fun y hy ↦ hcyl ?_
      rw [PiNat.mem_wordCylinder_iff] at hy ⊢
      intro i hi
      cases i with
      | zero => simp [hs0, hx0]
      | succ k =>
        rw [List.length_ofFn] at hi
        have hk : k < n := by omega
        have h1 := hy k (by simpa [w] using hk)
        simpa [w, hsk] using h1
    cases hx0 : x 0 with
    | false =>
      have hne1 := hcyl_half false shiftFalse (fun _ ↦ rfl) (fun _ _ ↦ rfl) hx0
      have := hμ'₁.1
      have hpos1 : (μ'₁ : Measure CantorSpace) (shiftFalse ⁻¹' U) ≠ 0 :=
        (hUo.preimage continuous_shiftFalse).measure_ne_zero _ hne1
      dsimp only [μ]
      rw [triadicIrrationalMixMeasure, Measure.coe_toProbabilityMeasure, add_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.map_apply continuous_shiftFalse.measurable hUo.measurableSet,
        Measure.map_apply continuous_shiftTrue.measurable hUo.measurableSet]
      exact add_ne_zero.mpr (Or.inl (mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hpos1))
    | true =>
      have hne2 := hcyl_half true shiftTrue (fun _ ↦ rfl) (fun _ _ ↦ rfl) hx0
      have := hμ'₂.1
      have hpos2 : (μ'₂ : Measure CantorSpace) (shiftTrue ⁻¹' U) ≠ 0 :=
        (hUo.preimage continuous_shiftTrue).measure_ne_zero _ hne2
      dsimp only [μ]
      rw [triadicIrrationalMixMeasure, Measure.coe_toProbabilityMeasure, add_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.map_apply continuous_shiftFalse.measurable hUo.measurableSet,
        Measure.map_apply continuous_shiftTrue.measurable hUo.measurableSet]
      exact add_ne_zero.mpr (Or.inr (mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hpos2))
  have hult : IsUltrahomogeneousMeasure μ := by
    refine ⟨hfull, fun P R f hf ↦ ?_⟩
    have hsplit_eq : ∀ p : P.cells,
        clopenMeas μ'₁ (pullClopenCont continuous_shiftFalse p.1) =
          clopenMeas μ'₁ (pullClopenCont continuous_shiftFalse (f p).1) ∧
        clopenMeas μ'₂ (pullClopenCont continuous_shiftTrue p.1) =
          clopenMeas μ'₂ (pullClopenCont continuous_shiftTrue (f p).1) := by
      intro p
      have hmr : clopenMeas μ p.1 = clopenMeas μ (f p).1 := congrArg NNReal.toReal (hf p)
      rw [clopenMeas_triadicIrrationalMixMeasure, clopenMeas_triadicIrrationalMixMeasure] at hmr
      exact triadic_irrational_mix_inj hα
        (hV₁ ▸ apply_clopens_mem_clopenValuesSet μ'₁ _)
        (hV₁ ▸ apply_clopens_mem_clopenValuesSet μ'₁ _)
        (hV₂ ▸ apply_clopens_mem_clopenValuesSet μ'₂ _)
        (hV₂ ▸ apply_clopens_mem_clopenValuesSet μ'₂ _) hmr
    have halfIso : ∀ (μ' : ProbabilityMeasure CantorSpace)
        (hfull' : Measure.IsOpenPosMeasure (μ' : Measure CantorSpace))
        (shift : CantorSpace → CantorSpace) (hshift : Continuous shift),
        (∀ p : P.cells, clopenMeas μ' (pullClopenCont hshift p.1) =
          clopenMeas μ' (pullClopenCont hshift (f p).1)) →
        ∃ (f_half : (halfRestrictionPartition shift hshift P).cells ≃
            (halfRestrictionPartition shift hshift R).cells),
          IsPartialMeasureIso μ' _ _ f_half ∧
          ∀ p : P.cells,
            ((pullClopenCont hshift p.1 : TopologicalSpace.Clopens _) : Set CantorSpace).Nonempty →
            ∃ c : (halfRestrictionPartition shift hshift P).cells,
              c.1 = pullClopenCont hshift p.1 ∧
              (f_half c).1 = pullClopenCont hshift (f p).1 := by
      intro μ' hfull' shift hshift hmeas_eq
      let Ph := halfRestrictionPartition shift hshift P
      let Rh := halfRestrictionPartition shift hshift R
      have hpull_inj_part : ∀ (Q : ClopenPartition) (q q' : Q.cells),
          ((pullClopenCont hshift q.1 : TopologicalSpace.Clopens _) : Set CantorSpace).Nonempty →
          pullClopenCont hshift q.1 = pullClopenCont hshift q'.1 → q = q' := by
        intro Q q q' ⟨y, hy⟩ heq
        by_contra hne
        have hy' : y ∈ (pullClopenCont hshift q'.1 : Set CantorSpace) := by
          rw [← congrArg (fun u : TopologicalSpace.Clopens CantorSpace ↦ (u : Set CantorSpace))
            heq]
          exact hy
        exact Set.disjoint_left.mp (Q.pairwiseDisjoint q.2 q'.2 (Subtype.coe_ne_coe.mpr hne)) hy hy'
      have hcell_ne : ∀ p : P.cells,
          ((pullClopenCont hshift p.1 : TopologicalSpace.Clopens _) : Set CantorSpace).Nonempty ↔
          ((pullClopenCont hshift (f p).1 : TopologicalSpace.Clopens _) :
            Set CantorSpace).Nonempty := by
        intro p
        rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, ne_eq, ne_eq]
        have h1 : (pullClopenCont hshift p.1 : Set CantorSpace) = ∅ ↔
            pullClopenCont hshift p.1 = ⊥ :=
          ⟨fun h ↦ TopologicalSpace.Clopens.ext h, fun h ↦ by simp [h]⟩
        have h2 : (pullClopenCont hshift (f p).1 : Set CantorSpace) = ∅ ↔
            pullClopenCont hshift (f p).1 = ⊥ :=
          ⟨fun h ↦ TopologicalSpace.Clopens.ext h, fun h ↦ by simp [h]⟩
        rw [h1, h2, ← clopenMeas_eq_zero_iff hfull', ← clopenMeas_eq_zero_iff hfull', hmeas_eq p]
      have hlift : ∀ (Q : ClopenPartition) (c : (halfRestrictionPartition shift hshift Q).cells),
          ∃ q : Q.cells, pullClopenCont hshift q.1 = c.1 := by
        intro Q c
        obtain ⟨u, huQ, huc⟩ := Finset.mem_image.mp (Finset.mem_filter.mp c.2).1
        exact ⟨⟨u, huQ⟩, huc⟩
      let fh : Ph.cells ≃ Rh.cells :=
        { toFun := fun c ↦
            let p := (hlift P c).choose
            ⟨pullClopenCont hshift (f p).1,
              Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(f p).1, (f p).2, rfl⟩,
                (hcell_ne p).mp ((hlift P c).choose_spec ▸ (Finset.mem_filter.mp c.2).2)⟩⟩
          invFun := fun d ↦
            let r := (hlift R d).choose
            ⟨pullClopenCont hshift (f.symm r).1,
              Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(f.symm r).1, (f.symm r).2, rfl⟩,
                by
                  have h1 := (hcell_ne (f.symm r)).mpr
                  rw [f.apply_symm_apply] at h1
                  exact h1 ((hlift R d).choose_spec ▸ (Finset.mem_filter.mp d.2).2)⟩⟩
          left_inv := fun c ↦ by
            apply Subtype.ext; dsimp only
            let p := (hlift P c).choose
            have hp_spec : pullClopenCont hshift p.1 = c.1 := (hlift P c).choose_spec
            let d : Rh.cells :=
              ⟨pullClopenCont hshift (f p).1,
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(f p).1, (f p).2, rfl⟩,
                  (hcell_ne p).mp (hp_spec ▸ (Finset.mem_filter.mp c.2).2)⟩⟩
            have hr_eq : (hlift R d).choose = f p :=
              hpull_inj_part R _ (f p) ((hlift R d).choose_spec.symm ▸ (Finset.mem_filter.mp d.2).2)
                (hlift R d).choose_spec
            rw [hr_eq, f.symm_apply_apply, hp_spec]
          right_inv := fun d ↦ by
            apply Subtype.ext; dsimp only
            let r := (hlift R d).choose
            have hr_spec : pullClopenCont hshift r.1 = d.1 := (hlift R d).choose_spec
            let c : Ph.cells :=
              ⟨pullClopenCont hshift (f.symm r).1,
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(f.symm r).1, (f.symm r).2, rfl⟩,
                  by
                    have h1 := (hcell_ne (f.symm r)).mpr
                    rw [f.apply_symm_apply] at h1
                    exact h1 (hr_spec ▸ (Finset.mem_filter.mp d.2).2)⟩⟩
            have hp_eq : (hlift P c).choose = f.symm r :=
              hpull_inj_part P _ (f.symm r)
                ((hlift P c).choose_spec.symm ▸ (Finset.mem_filter.mp c.2).2)
                (hlift P c).choose_spec
            rw [hp_eq, f.apply_symm_apply, hr_spec] }
      refine ⟨fh, fun c ↦ ?_, fun p hpne ↦ ?_⟩
      · have h1 := hmeas_eq (hlift P c).choose
        rw [(hlift P c).choose_spec] at h1
        exact NNReal.coe_injective h1
      · let c : Ph.cells :=
          ⟨pullClopenCont hshift p.1,
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩, hpne⟩⟩
        have hpc : (hlift P c).choose = p :=
          hpull_inj_part P _ p ((hlift P c).choose_spec.symm ▸ hpne) (hlift P c).choose_spec
        refine ⟨c, rfl, ?_⟩
        exact congrArg (fun q : P.cells ↦ pullClopenCont hshift (f q).1) hpc
    obtain ⟨f₁, hf₁_iso, hcell₁⟩ :=
      halfIso μ'₁ hμ'₁.1 shiftFalse continuous_shiftFalse fun p ↦ (hsplit_eq p).1
    obtain ⟨f₂, hf₂_iso, hcell₂⟩ :=
      halfIso μ'₂ hμ'₂.1 shiftTrue continuous_shiftTrue fun p ↦ (hsplit_eq p).2
    obtain ⟨φ₁, hφ₁⟩ := (isUltrahomogeneousMeasure_of_isGoodMeasureAux hμ'₁).2 _ _ f₁ hf₁_iso
    obtain ⟨φ₂, hφ₂⟩ := (isUltrahomogeneousMeasure_of_isGoodMeasureAux hμ'₂).2 _ _ f₂ hf₂_iso
    let φ : CantorSpace ≃ₜ CantorSpace := glueHalfHomeo φ₁.1 φ₂.1
    have hφ_mem : φ ∈ MeasurePreservingHomeo μ :=
      glueHalfHomeo_mem_measurePreservingHomeo φ₁ φ₂
    have himg_half : ∀ (μ' : ProbabilityMeasure CantorSpace)
        (shift : CantorSpace → CantorSpace) (hshift : Continuous shift)
        (fh : (halfRestrictionPartition shift hshift P).cells ≃
          (halfRestrictionPartition shift hshift R).cells)
        (φh : MeasurePreservingHomeo μ'),
        (∀ c, (φh.1 : CantorSpace → CantorSpace) '' (c.1 : Set CantorSpace) =
          ((fh c).1 : Set CantorSpace)) →
        (∀ p : P.cells,
          ((pullClopenCont hshift p.1 : TopologicalSpace.Clopens _) : Set CantorSpace).Nonempty →
          ∃ c, c.1 = pullClopenCont hshift p.1 ∧ (fh c).1 = pullClopenCont hshift (f p).1) →
        (∀ p : P.cells,
          ((pullClopenCont hshift (f p).1 : TopologicalSpace.Clopens _) :
            Set CantorSpace).Nonempty →
          ((pullClopenCont hshift p.1 : TopologicalSpace.Clopens _) :
            Set CantorSpace).Nonempty) →
        ∀ p : P.cells,
          (φh.1 : CantorSpace → CantorSpace) ''
            (pullClopenCont hshift p.1 : Set CantorSpace) =
            (pullClopenCont hshift (f p).1 : Set CantorSpace) := by
      intro μ' shift hshift fh φh hφh hcell hback p
      by_cases hpne :
          ((pullClopenCont hshift p.1 : TopologicalSpace.Clopens _) : Set CantorSpace).Nonempty
      · obtain ⟨c, hc1, hc2⟩ := hcell p hpne
        have h1 := hφh c
        rw [hc1, hc2] at h1
        exact h1
      · rw [Set.not_nonempty_iff_eq_empty] at hpne
        have hfp_emp : (pullClopenCont hshift (f p).1 : Set CantorSpace) = ∅ := by
          by_contra hne
          obtain ⟨x, hx⟩ := hback p (Set.nonempty_iff_ne_empty.mpr hne)
          rw [hpne] at hx
          exact hx
        rw [hpne, hfp_emp, image_empty]
    have hback_of_eq : ∀ (μ' : ProbabilityMeasure CantorSpace)
        (hfull' : Measure.IsOpenPosMeasure (μ' : Measure CantorSpace))
        (shift : CantorSpace → CantorSpace) (hshift : Continuous shift),
        (∀ p : P.cells, clopenMeas μ' (pullClopenCont hshift p.1) =
          clopenMeas μ' (pullClopenCont hshift (f p).1)) →
        ∀ p : P.cells,
          ((pullClopenCont hshift (f p).1 : TopologicalSpace.Clopens _) :
            Set CantorSpace).Nonempty →
          ((pullClopenCont hshift p.1 : TopologicalSpace.Clopens _) :
            Set CantorSpace).Nonempty := by
      intro μ' hfull' shift hshift heq p ⟨y, hy⟩
      have hpos : 0 < clopenMeas μ' (pullClopenCont hshift (f p).1) :=
        clopenMeas_pos_of_nonempty hfull' ⟨y, hy⟩
      rw [← heq p] at hpos
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 : clopenMeas μ' (pullClopenCont hshift p.1) = 0 := by
        rw [show pullClopenCont hshift p.1 = ⊥ from TopologicalSpace.Clopens.ext hemp,
          clopenMeas_bot]
      linarith
    have himg1 := himg_half μ'₁ shiftFalse continuous_shiftFalse f₁ φ₁ hφ₁ hcell₁
      (hback_of_eq μ'₁ hμ'₁.1 shiftFalse continuous_shiftFalse fun p ↦ (hsplit_eq p).1)
    have himg2 := himg_half μ'₂ shiftTrue continuous_shiftTrue f₂ φ₂ hφ₂ hcell₂
      (hback_of_eq μ'₂ hμ'₂.1 shiftTrue continuous_shiftTrue fun p ↦ (hsplit_eq p).2)
    refine ⟨⟨φ, hφ_mem⟩, fun p ↦ ?_⟩
    have hglued_img : ∀ (S T : Set CantorSpace),
        (φ₁.1 : CantorSpace → CantorSpace) '' (shiftFalse ⁻¹' S) = shiftFalse ⁻¹' T →
        (φ₂.1 : CantorSpace → CantorSpace) '' (shiftTrue ⁻¹' S) = shiftTrue ⁻¹' T →
        (φ : CantorSpace → CantorSpace) '' S = T := by
      intro S T hS1 hS2
      ext y
      simp only [mem_image]
      refine ⟨?_, fun hyT ↦ ?_⟩
      · rintro ⟨x, hxS, rfl⟩
        cases hx0 : x 0 with
        | false =>
          have hmem : φ₁.1 (unconsCantor x) ∈ shiftFalse ⁻¹' T :=
            hS1 ▸ ⟨unconsCantor x,
              by change shiftFalse (unconsCantor x) ∈ S; rwa [shiftFalse_unconsCantor hx0], rfl⟩
          simpa [φ, glueHalfHomeo, glueHalfFun, hx0] using hmem
        | true =>
          have hmem : φ₂.1 (unconsCantor x) ∈ shiftTrue ⁻¹' T :=
            hS2 ▸ ⟨unconsCantor x,
              by change shiftTrue (unconsCantor x) ∈ S; rwa [shiftTrue_unconsCantor hx0], rfl⟩
          simpa [φ, glueHalfHomeo, glueHalfFun, hx0] using hmem
      · cases hy0 : y 0 with
        | false =>
          have hy1 : unconsCantor y ∈ shiftFalse ⁻¹' T := by
            change shiftFalse (unconsCantor y) ∈ T; rwa [shiftFalse_unconsCantor hy0]
          rw [← hS1] at hy1
          rcases hy1 with ⟨z, hzS, hzy⟩
          refine ⟨shiftFalse z, hzS, ?_⟩
          calc φ (shiftFalse z) = shiftFalse (φ₁.1 z) := glueHalfFun_shiftFalse φ₁.1 φ₂.1 z
            _ = shiftFalse (unconsCantor y) := by rw [hzy]
            _ = y := shiftFalse_unconsCantor hy0
        | true =>
          have hy2 : unconsCantor y ∈ shiftTrue ⁻¹' T := by
            change shiftTrue (unconsCantor y) ∈ T; rwa [shiftTrue_unconsCantor hy0]
          rw [← hS2] at hy2
          rcases hy2 with ⟨z, hzS, hzy⟩
          refine ⟨shiftTrue z, hzS, ?_⟩
          calc φ (shiftTrue z) = shiftTrue (φ₂.1 z) := glueHalfFun_shiftTrue φ₁.1 φ₂.1 z
            _ = shiftTrue (unconsCantor y) := by rw [hzy]
            _ = y := shiftTrue_unconsCantor hy0
    exact hglued_img _ _ (himg1 p) (himg2 p)
  have hnot_max : ¬ IsMaximalMeasure μ := by
    intro hmax
    let C₁ : TopologicalSpace.Clopens CantorSpace := prefixClopen 0 (fun _ ↦ false)
    have hC₁_m : clopenMeas μ C₁ = 1 / 3 := clopenMeas_mix_halfFalse μ'₁ μ'₂
    obtain ⟨P, e, he⟩ := hmax.1 3 (fun _ ↦ 1 / 3) (by omega)
      (fun _ ↦ ⟨⟨C₁, hC₁_m⟩, by norm_num⟩) (by simp)
    have hsub_C₁ : ∀ i : Fin 3, ((e i).1 : Set CantorSpace) ⊆ (C₁ : Set CantorSpace) := by
      intro i
      have hi : clopenMeas μ (e i).1 = 1 / 3 := he i
      rw [clopenMeas_triadicIrrationalMixMeasure] at hi
      have heq0 : (1 / 3 : ℝ) * clopenMeas μ'₁ (pullClopenCont continuous_shiftFalse (e i).1) +
          (2 / 3 : ℝ) * clopenMeas μ'₂ (pullClopenCont continuous_shiftTrue (e i).1) =
          (1 / 3 : ℝ) * 1 + (2 / 3 : ℝ) * 0 := by linarith
      have h2_0 := (triadic_irrational_mix_inj hα
        (hV₁ ▸ apply_clopens_mem_clopenValuesSet μ'₁ _)
        (hV₁ ▸ one_mem_clopenValuesSet μ'₁)
        (hV₂ ▸ apply_clopens_mem_clopenValuesSet μ'₂ _)
        (hV₂ ▸ zero_mem_clopenValuesSet μ'₂) heq0).2
      have hbot := (clopenMeas_eq_zero_iff hμ'₂.1 _).mp h2_0
      intro x hx
      rw [mem_prefixClopen_iff]
      intro j
      have hj0 : j = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := by
        apply Subtype.ext; have := Finset.mem_Iic.mp j.2; change j.1 = 0; omega
      subst hj0
      cases hx0 : x 0 with
      | false => rfl
      | true =>
        have hst : shiftTrue (unconsCantor x) = x := shiftTrue_unconsCantor hx0
        have hmem : unconsCantor x ∈
            (pullClopenCont continuous_shiftTrue (e i).1 : Set CantorSpace) := by
          change shiftTrue (unconsCantor x) ∈ ((e i).1 : Set CantorSpace); rwa [hst]
        rw [hbot] at hmem
        exact False.elim hmem
    obtain ⟨p, hxp, -⟩ := P.existsUnique_mem (shiftTrue (fun _ ↦ false))
    have hxC₁ := hsub_C₁ (e.symm p) (by simpa [e.apply_symm_apply] using hxp)
    rw [mem_prefixClopen_iff] at hxC₁
    have hcontra := hxC₁ ⟨0, Finset.mem_Iic.mpr le_rfl⟩
    simp [shiftTrue] at hcontra
  exact ⟨hfull, hult, hnot_max, fun hgood ↦ hnot_max (isMaximalMeasure_of_isGoodMeasure hgood)⟩

/-- **Example 3.5** (`\label{exm:non-good-ultra}`, richness and non-transitivity): For the mixture
$\mu = \frac{1}{3}\mu'_1 + \frac{2}{3}\mu'_2$, $\mathrm{Homeo}(2^{\mathbb{N}}, \mu)$ is nontrivial
(rich), yet every $\varphi \in \mathrm{Homeo}(2^{\mathbb{N}}, \mu)$ leaves the clopen halves
$\{x \mid x(0) = \mathrm{false}\}$ and $\{x \mid x(0) = \mathrm{true}\}$ invariant, so its action on
$2^{\mathbb{N}}$ is not transitive. -/
theorem example_nonGood_ultrahomogeneous_not_transitive {α : ℝ} (hα : Irrational α)
    {μ'₁ μ'₂ : ProbabilityMeasure CantorSpace}
    (hμ'₁ : IsGoodMeasure μ'₁)
    (hfull₂ : Measure.IsOpenPosMeasure (μ'₂ : Measure CantorSpace))
    (hV₁ : clopenValuesSet μ'₁ = triadicValues)
    (hV₂ : clopenValuesSet μ'₂ = irrationalRotValues α) :
    MeasurePreservingHomeo (triadicIrrationalMixMeasure μ'₁ μ'₂) ≠ ⊥ ∧
      ∀ φ ∈ MeasurePreservingHomeo (triadicIrrationalMixMeasure μ'₁ μ'₂),
        ∀ x : CantorSpace, x 0 = false → (φ x) 0 = false := by
  classical
  let μ := triadicIrrationalMixMeasure μ'₁ μ'₂
  have hnontriv : MeasurePreservingHomeo μ ≠ ⊥ := by
    have hmax₁ : IsMaximalMeasure μ'₁ := isMaximalMeasure_of_isGoodMeasure hμ'₁
    have h13 : (1 / 3 : ℝ) ∈ clopenValuesSet μ'₁ := by
      rw [hV₁]; exact ⟨⟨by norm_num, by norm_num⟩, 1, 1, by norm_num⟩
    obtain ⟨P₁, e₁, he₁⟩ := hmax₁.1 3 (fun _ ↦ 1 / 3) (by omega)
      (fun _ ↦ ⟨h13, by norm_num⟩) (by simp)
    let f₁ : P₁.cells ≃ P₁.cells := e₁.symm.trans ((Equiv.swap (0 : Fin 3) 1).trans e₁)
    have hf₁ : IsPartialMeasureIso μ'₁ P₁ P₁ f₁ := fun p ↦ by
      apply NNReal.coe_injective
      change clopenMeas μ'₁ p.1 = clopenMeas μ'₁ (f₁ p).1
      rw [← e₁.apply_symm_apply p]
      dsimp only [f₁]
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact (he₁ _).trans (he₁ _).symm
    obtain ⟨ψ₁, hψ₁⟩ := (isUltrahomogeneousMeasure_of_isGoodMeasureAux hμ'₁).2 P₁ P₁ f₁ hf₁
    have hψ₁_ne : ψ₁.1 ≠ 1 := by
      intro h1
      have himg := hψ₁ (e₁ 0)
      rw [h1, show ((1 : CantorSpace ≃ₜ CantorSpace) : CantorSpace → CantorSpace) = id from rfl,
        image_id] at himg
      simp only [f₁, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.swap_apply_left] at himg
      have hdisj := P₁.pairwiseDisjoint (e₁ 0).2 (e₁ 1).2
        (Subtype.coe_ne_coe.mpr (e₁.injective.ne (by decide)))
      dsimp only [onFun] at hdisj
      rw [himg, disjoint_self, Set.bot_eq_empty] at hdisj
      obtain ⟨z, hz⟩ := P₁.nonempty_cells _ (e₁ 1).2
      rw [hdisj] at hz
      exact hz
    let φ₂ : MeasurePreservingHomeo μ'₂ := ⟨1, (MeasurePreservingHomeo μ'₂).one_mem⟩
    let φ : CantorSpace ≃ₜ CantorSpace := glueHalfHomeo ψ₁.1 φ₂.1
    have hφ_mem : φ ∈ MeasurePreservingHomeo μ :=
      glueHalfHomeo_mem_measurePreservingHomeo ψ₁ φ₂
    have hφ_ne : φ ≠ 1 := by
      intro h1
      apply hψ₁_ne
      ext y n
      have heq := congrFun
        (congrArg (fun f : CantorSpace ≃ₜ CantorSpace ↦ (f : CantorSpace → CantorSpace)) h1)
        (shiftFalse y)
      have hcoord := congrFun heq (n + 1)
      have hl : (φ (shiftFalse y)) (n + 1) = ψ₁.1 y n := by
        change (glueHalfFun ψ₁.1 φ₂.1 (shiftFalse y)) (n + 1) = ψ₁.1 y n
        rw [glueHalfFun_shiftFalse]
        rfl
      have hr : ((1 : CantorSpace ≃ₜ CantorSpace) (shiftFalse y)) (n + 1) = y n := rfl
      exact hl.symm.trans (hcoord.trans hr)
    rw [Subgroup.ne_bot_iff_exists_ne_one]
    exact ⟨⟨φ, hφ_mem⟩, fun h ↦ hφ_ne (congrArg Subtype.val h)⟩
  refine ⟨hnontriv, fun φ hφ x hx0 ↦ ?_⟩
  let C₁ : TopologicalSpace.Clopens CantorSpace := prefixClopen 0 (fun _ ↦ false)
  have hC₁_m : clopenMeas μ C₁ = 1 / 3 := clopenMeas_mix_halfFalse μ'₁ μ'₂
  let U : TopologicalSpace.Clopens CantorSpace := pullClopenCont φ.symm.continuous C₁
  have hU_m : clopenMeas μ U = 1 / 3 := by
    have hmp := (mem_measurePreservingHomeo_iff_forall_clopens.mp
      ((MeasurePreservingHomeo μ).inv_mem hφ)) C₁
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_inj] at hmp
    exact (congrArg NNReal.toReal hmp).trans hC₁_m
  rw [clopenMeas_triadicIrrationalMixMeasure] at hU_m
  have heq0 : (1 / 3 : ℝ) * clopenMeas μ'₁ (pullClopenCont continuous_shiftFalse U) +
      (2 / 3 : ℝ) * clopenMeas μ'₂ (pullClopenCont continuous_shiftTrue U) =
      (1 / 3 : ℝ) * 1 + (2 / 3 : ℝ) * 0 := by linarith
  have h2_0 := (triadic_irrational_mix_inj hα
    (hV₁ ▸ apply_clopens_mem_clopenValuesSet μ'₁ _)
    (hV₁ ▸ one_mem_clopenValuesSet μ'₁)
    (hV₂ ▸ apply_clopens_mem_clopenValuesSet μ'₂ _)
    (hV₂ ▸ zero_mem_clopenValuesSet μ'₂) heq0).2
  have hbot := (clopenMeas_eq_zero_iff hfull₂ _).mp h2_0
  have hxC₁ : x ∈ (C₁ : Set CantorSpace) := (mem_prefixClopen_iff 0 _ x).mpr fun i ↦ by
    have hi0 : i = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ :=
      Subtype.ext (Nat.le_zero.mp (Finset.mem_Iic.mp i.2))
    subst hi0; exact hx0
  have hφxU : φ x ∈ (U : Set CantorSpace) := by
    change φ.symm (φ x) ∈ (C₁ : Set CantorSpace)
    simpa using hxC₁
  by_contra htrue
  have hφx1 : (φ x) 0 = true := by cases h0 : (φ x) 0 <;> simp_all
  have hst : shiftTrue (unconsCantor (φ x)) = φ x := shiftTrue_unconsCantor hφx1
  have hmem : unconsCantor (φ x) ∈
      (pullClopenCont continuous_shiftTrue U : Set CantorSpace) := by
    change shiftTrue (unconsCantor (φ x)) ∈ (U : Set CantorSpace)
    rwa [hst]
  rw [hbot] at hmem
  exact hmem

end Example35

/-! ### 2. Example 3.6: Rigid Ultrahomogeneous Measures (`\label{exm:PN-homo-bad}`) -/

section Example36

private abbrev PrefixWord (n : ℕ) : Type := ∀ _ : Finset.Iic n, Bool

private lemma signed_base3_zero : ∀ (c : ℕ) (d : Fin c → ℤ),
    (∀ i : Fin c, -2 ≤ d i ∧ d i ≤ 2) →
    ((3 : ℤ) ^ c ∣ ∑ i : Fin c, d i * (3 : ℤ) ^ i.1) →
    ∀ i : Fin c, d i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | c + 1, d, hd, hdvd, i => by
    rw [Fin.sum_univ_succ] at hdvd
    have hsum3 : (∑ j : Fin c, d j.succ * (3 : ℤ) ^ (j.succ : ℕ)) =
        3 * ∑ j : Fin c, d j.succ * (3 : ℤ) ^ j.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change d j.succ * (3 : ℤ) ^ (j.1 + 1) = 3 * (d j.succ * (3 : ℤ) ^ j.1)
      rw [pow_succ']
      ring
    rw [hsum3, pow_succ'] at hdvd
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one] at hdvd
    have hd0_dvd : (3 : ℤ) ∣ d 0 :=
      (Int.dvd_add_left (dvd_mul_right 3 _)).mp (dvd_trans (dvd_mul_right 3 _) hdvd)
    have hd0 : d 0 = 0 := by
      rcases hd0_dvd with ⟨q, hq⟩
      have h0 := hd 0
      omega
    rw [hd0, zero_add] at hdvd
    have hdvd' : (3 : ℤ) ^ c ∣ ∑ j : Fin c, d j.succ * (3 : ℤ) ^ j.1 :=
      (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hdvd
    have hrest := signed_base3_zero c (fun j ↦ d j.succ) (fun j ↦ hd j.succ) hdvd'
    cases i using Fin.cases with
    | zero => exact hd0
    | succ j => exact hrest j

private noncomputable def injRatDenom : ℕ → ℤ
  | 0 => 3
  | m + 1 => (3 : ℤ) ^ (Fintype.card (PrefixWord m) + 1) * injRatDenom m

private noncomputable def injRatNum : ∀ n, PrefixWord n → ℤ
  | 0, s => if s ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = false then 1 else 2
  | m + 1, s' =>
    let s : PrefixWord m := Preorder.frestrictLe₂ (π := fun _ ↦ Bool) m.le_succ s'
    let c : ℕ := Fintype.card (PrefixWord m)
    let idx : ℕ := (Fintype.equivFin (PrefixWord m) s).1
    if s' ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩ = false then
      (3 : ℤ) ^ c * injRatNum m s + (3 : ℤ) ^ idx
    else
      2 * (3 : ℤ) ^ c * injRatNum m s - (3 : ℤ) ^ idx

private lemma snocBool_last (m : ℕ) (s : PrefixWord m) (b : Bool) :
    snocBool m s b ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩ = b := by
  have h : snocBool m s b = fun i : Finset.Iic (m + 1) ↦
      if h : i.1 ≤ m then s ⟨i.1, Finset.mem_Iic.mpr h⟩ else b := rfl
  rw [h]
  simp

private lemma injRatNum_snocBool_false (m : ℕ) (s : PrefixWord m) :
    injRatNum (m + 1) (snocBool m s false) =
      (3 : ℤ) ^ Fintype.card (PrefixWord m) * injRatNum m s +
        (3 : ℤ) ^ (Fintype.equivFin (PrefixWord m) s).1 := by
  simp [injRatNum, frestrictLe_snocBool, snocBool_last]

private lemma injRatNum_snocBool_true (m : ℕ) (s : PrefixWord m) :
    injRatNum (m + 1) (snocBool m s true) =
      2 * (3 : ℤ) ^ Fintype.card (PrefixWord m) * injRatNum m s -
        (3 : ℤ) ^ (Fintype.equivFin (PrefixWord m) s).1 := by
  simp [injRatNum, frestrictLe_snocBool, snocBool_last]

private lemma injRatNum_coh (m : ℕ) (s : PrefixWord m) :
    injRatNum (m + 1) (snocBool m s false) + injRatNum (m + 1) (snocBool m s true) =
      (3 : ℤ) ^ (Fintype.card (PrefixWord m) + 1) * injRatNum m s := by
  rw [injRatNum_snocBool_false, injRatNum_snocBool_true, pow_succ']
  ring

private lemma injRatNum_pos : ∀ (n : ℕ) (s : PrefixWord n), 1 ≤ injRatNum n s
  | 0, s => by
    dsimp only [injRatNum]
    split_ifs <;> norm_num
  | m + 1, s' => by
    let s : PrefixWord m := Preorder.frestrictLe₂ (π := fun _ ↦ Bool) m.le_succ s'
    have ih := injRatNum_pos m s
    rcases (eq_snocBool_iff m s s').mp rfl with h | h
    · rw [h, injRatNum_snocBool_false]
      have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ Fintype.card (PrefixWord m) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℤ) ≤ (3 : ℤ) ^ (Fintype.equivFin (PrefixWord m) s).1 :=
        one_le_pow₀ (by norm_num)
      nlinarith
    · rw [h, injRatNum_snocBool_true]
      have hlt : (Fintype.equivFin (PrefixWord m) s).1 < Fintype.card (PrefixWord m) :=
        (Fintype.equivFin (PrefixWord m) s).2
      have hle : (3 : ℤ) ^ (Fintype.equivFin (PrefixWord m) s).1 ≤
          (3 : ℤ) ^ Fintype.card (PrefixWord m) :=
        pow_le_pow_right₀ (by norm_num) hlt.le
      have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ Fintype.card (PrefixWord m) := one_le_pow₀ (by norm_num)
      nlinarith

private lemma injRatDenom_pos : ∀ n : ℕ, 1 ≤ injRatDenom n
  | 0 => by decide
  | m + 1 => by
    rw [injRatDenom]
    have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ (Fintype.card (PrefixWord m) + 1) := one_le_pow₀ (by norm_num)
    have h2 := injRatDenom_pos m
    nlinarith

private lemma sum_prefixWord_succ {M : Type*} [AddCommMonoid M] (m : ℕ)
    (g : PrefixWord (m + 1) → M) :
    ∑ s' : PrefixWord (m + 1), g s' =
      ∑ s : PrefixWord m, (g (snocBool m s false) + g (snocBool m s true)) := by
  classical
  have hpair : ∀ s : PrefixWord m,
      g (snocBool m s false) + g (snocBool m s true) =
        ∑ s' ∈ ({snocBool m s false, snocBool m s true} : Finset (PrefixWord (m + 1))),
          g s' :=
    fun s ↦ (Finset.sum_pair (snocBool_false_ne_true m s)).symm
  simp_rw [hpair]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, ← eq_snocBool_iff]
    exact ⟨fun _ ↦ ⟨Preorder.frestrictLe₂ (π := fun _ ↦ Bool) m.le_succ s', rfl⟩,
      fun _ ↦ trivial⟩
  · intro s₁ _ s₂ _ hne
    dsimp only [onFun]
    rw [Finset.disjoint_left]
    intro s' hs1 hs2
    simp only [Finset.mem_insert, Finset.mem_singleton, ← eq_snocBool_iff] at hs1 hs2
    exact hne (hs1.symm.trans hs2)

private lemma injRatNum_sum : ∀ n : ℕ, ∑ s : PrefixWord n, injRatNum n s = injRatDenom n
  | 0 => by
    let e0 : PrefixWord 0 ≃ Bool :=
      { toFun := fun s ↦ s ⟨0, Finset.mem_Iic.mpr le_rfl⟩
        invFun := fun b _ ↦ b
        left_inv := fun s ↦ by
          funext i
          have hi : i = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := by
            apply Subtype.ext; have := Finset.mem_Iic.mp i.2; change i.1 = 0; omega
          subst hi; rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e0 (fun s ↦ injRatNum 0 s) (fun b ↦ if b = false then (1 : ℤ) else 2)
      (fun _ ↦ rfl), Fintype.sum_bool]
    simp [injRatDenom]
  | m + 1 => by
    rw [sum_prefixWord_succ m (injRatNum (m + 1))]
    simp_rw [injRatNum_coh, ← Finset.mul_sum, injRatNum_sum m, injRatDenom]

private lemma injRat_le_pow : ∀ (n : ℕ) (s : PrefixWord n),
    (injRatNum n s : ℝ) / (injRatDenom n : ℝ) ≤ (2 / 3 : ℝ) ^ (n + 1)
  | 0, s => by
    have hnum : (injRatNum 0 s : ℝ) ≤ 2 := by
      dsimp only [injRatNum]; split_ifs <;> norm_num
    have hden : (injRatDenom 0 : ℝ) = 3 := by simp [injRatDenom]
    rw [hden, pow_one]
    exact div_le_div_of_nonneg_right hnum (by norm_num)
  | m + 1, s' => by
    let s : PrefixWord m := Preorder.frestrictLe₂ (π := fun _ ↦ Bool) m.le_succ s'
    let c : ℕ := Fintype.card (PrefixWord m)
    have h3c : (0 : ℝ) < (3 : ℝ) ^ c := by positivity
    have hden_pos : (0 : ℝ) < (injRatDenom m : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (injRatDenom_pos m)
    have hnum_le : injRatNum (m + 1) s' ≤ 2 * (3 : ℤ) ^ c * injRatNum m s := by
      have hlt : (Fintype.equivFin (PrefixWord m) s).1 < c := (Fintype.equivFin (PrefixWord m) s).2
      have hle : (3 : ℤ) ^ (Fintype.equivFin (PrefixWord m) s).1 ≤ (3 : ℤ) ^ c :=
        pow_le_pow_right₀ (by norm_num) hlt.le
      have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ (Fintype.equivFin (PrefixWord m) s).1 :=
        one_le_pow₀ (by norm_num)
      have hk := injRatNum_pos m s
      rcases (eq_snocBool_iff m s s').mp rfl with h | h
      · rw [h, injRatNum_snocBool_false]; nlinarith
      · rw [h, injRatNum_snocBool_true]; nlinarith
    have hnum_le_r : (injRatNum (m + 1) s' : ℝ) ≤ 2 * (3 : ℝ) ^ c * (injRatNum m s : ℝ) := by
      exact_mod_cast hnum_le
    have hden_eq : (injRatDenom (m + 1) : ℝ) = 3 * (3 : ℝ) ^ c * (injRatDenom m : ℝ) := by
      simp only [injRatDenom, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_succ', c]
    calc (injRatNum (m + 1) s' : ℝ) / (injRatDenom (m + 1) : ℝ)
        = (injRatNum (m + 1) s' : ℝ) / (3 * (3 : ℝ) ^ c * (injRatDenom m : ℝ)) := by rw [hden_eq]
      _ ≤ (2 * (3 : ℝ) ^ c * (injRatNum m s : ℝ)) / (3 * (3 : ℝ) ^ c * (injRatDenom m : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le_r (by positivity)
      _ = (2 / 3 : ℝ) * ((injRatNum m s : ℝ) / (injRatDenom m : ℝ)) := by
          have : (3 : ℝ) ^ c ≠ 0 := h3c.ne'
          have : (injRatDenom m : ℝ) ≠ 0 := hden_pos.ne'
          field_simp
      _ ≤ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left (injRat_le_pow m s) (by norm_num)
      _ = (2 / 3 : ℝ) ^ (m + 2) := (pow_succ' (2 / 3 : ℝ) (m + 1)).symm

private lemma injRatNum_subset_inj : ∀ (n : ℕ) (A B : Finset (PrefixWord n)),
    ∑ s ∈ A, injRatNum n s = ∑ s ∈ B, injRatNum n s → A = B
  | 0, A, B, hsum => by
    let e0 : PrefixWord 0 ≃ Bool :=
      { toFun := fun s ↦ s ⟨0, Finset.mem_Iic.mpr le_rfl⟩
        invFun := fun b _ ↦ b
        left_inv := fun s ↦ by
          funext i
          have hi : i = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ :=
            Subtype.ext (Nat.le_zero.mp (Finset.mem_Iic.mp i.2))
          subst hi; rfl
        right_inv := fun _ ↦ rfl }
    have hcalc : ∀ C : Finset (PrefixWord 0),
        ∑ s ∈ C, injRatNum 0 s =
          (if e0.symm true ∈ C then (2 : ℤ) else 0) +
            (if e0.symm false ∈ C then 1 else 0) := by
      intro C
      rw [← Finset.univ_inter C, ← Finset.sum_ite_mem Finset.univ C]
      rw [Fintype.sum_equiv e0 _
        (fun b ↦ if e0.symm b ∈ C then (if b = false then (1 : ℤ) else 2) else 0)
        (fun s ↦ by
          have hs0 : e0.symm (e0 s) = s := e0.symm_apply_apply s
          change (if s ∈ C then injRatNum 0 s else 0) =
            if e0.symm (e0 s) ∈ C then (if e0 s = false then 1 else 2) else 0
          rw [hs0]
          rfl)]
      simp
    rw [hcalc A, hcalc B] at hsum
    ext s
    rw [← e0.symm_apply_apply s]
    by_cases hAf : e0.symm false ∈ A <;> by_cases hAt : e0.symm true ∈ A <;>
      by_cases hBf : e0.symm false ∈ B <;> by_cases hBt : e0.symm true ∈ B
    all_goals simp only [hAf, hAt, hBf, hBt, ↓reduceIte] at hsum
    all_goals try omega
    all_goals cases h : e0 s <;> simp [hAf, hAt, hBf, hBt]
  | m + 1, A, B, hsum => by
    let c := Fintype.card (PrefixWord m)
    let e := Fintype.equivFin (PrefixWord m)
    let α0 (s : PrefixWord m) : ℤ := if snocBool m s false ∈ A then 1 else 0
    let α1 (s : PrefixWord m) : ℤ := if snocBool m s true ∈ A then 1 else 0
    let β0 (s : PrefixWord m) : ℤ := if snocBool m s false ∈ B then 1 else 0
    let β1 (s : PrefixWord m) : ℤ := if snocBool m s true ∈ B then 1 else 0
    have hdecomp : ∀ (C : Finset (PrefixWord (m + 1))) (γ0 γ1 : PrefixWord m → ℤ),
        (∀ s, γ0 s = if snocBool m s false ∈ C then 1 else 0) →
        (∀ s, γ1 s = if snocBool m s true ∈ C then 1 else 0) →
        ∑ s' ∈ C, injRatNum (m + 1) s' =
          (3 : ℤ) ^ c * (∑ s : PrefixWord m, (γ0 s + 2 * γ1 s) * injRatNum m s) +
            ∑ s : PrefixWord m, (γ0 s - γ1 s) * (3 : ℤ) ^ (e s).1 := by
      intro C γ0 γ1 hγ0 hγ1
      rw [← Finset.univ_inter C, ← Finset.sum_ite_mem Finset.univ C,
        sum_prefixWord_succ m (fun s' ↦ if s' ∈ C then injRatNum (m + 1) s' else 0),
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hγ0 s, hγ1 s, injRatNum_snocBool_false, injRatNum_snocBool_true]
      split_ifs <;> ring
    rw [hdecomp A α0 α1 (fun _ ↦ rfl) (fun _ ↦ rfl),
      hdecomp B β0 β1 (fun _ ↦ rfl) (fun _ ↦ rfl)] at hsum
    let d : Fin c → ℤ := fun i ↦ (α0 (e.symm i) - α1 (e.symm i)) - (β0 (e.symm i) - β1 (e.symm i))
    have hd_bound : ∀ i : Fin c, -2 ≤ d i ∧ d i ≤ 2 := by
      intro i
      dsimp only [d, α0, α1, β0, β1]
      split_ifs <;> omega
    have hd_dvd : (3 : ℤ) ^ c ∣ ∑ i : Fin c, d i * (3 : ℤ) ^ i.1 := by
      have heq_idx : (∑ i : Fin c, d i * (3 : ℤ) ^ i.1) =
          (∑ s : PrefixWord m, (α0 s - α1 s) * (3 : ℤ) ^ (e s).1) -
            (∑ s : PrefixWord m, (β0 s - β1 s) * (3 : ℤ) ^ (e s).1) := by
        rw [← Finset.sum_sub_distrib]
        refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
        simp only [d, Equiv.apply_symm_apply]
        ring
      rw [heq_idx]
      refine ⟨(∑ s : PrefixWord m, (β0 s + 2 * β1 s) * injRatNum m s) -
        (∑ s : PrefixWord m, (α0 s + 2 * α1 s) * injRatNum m s), ?_⟩
      linarith
    have hd_zero := signed_base3_zero c d hd_bound hd_dvd
    have hdiff_eq : ∀ s : PrefixWord m, α0 s - α1 s = β0 s - β1 s := by
      intro s
      have h0 := hd_zero (e s)
      dsimp only [d] at h0
      rw [e.symm_apply_apply] at h0
      omega
    have hsum_3c : (3 : ℤ) ^ c * (∑ s : PrefixWord m, (α0 s + 2 * α1 s) * injRatNum m s) =
        (3 : ℤ) ^ c * (∑ s : PrefixWord m, (β0 s + 2 * β1 s) * injRatNum m s) := by
      have htail : (∑ s : PrefixWord m, (α0 s - α1 s) * (3 : ℤ) ^ (e s).1) =
          ∑ s : PrefixWord m, (β0 s - β1 s) * (3 : ℤ) ^ (e s).1 :=
        Finset.sum_congr rfl fun s _ ↦ by rw [hdiff_eq s]
      linarith
    have hsum_cancel : (∑ s : PrefixWord m, (α0 s + 2 * α1 s) * injRatNum m s) =
        ∑ s : PrefixWord m, (β0 s + 2 * β1 s) * injRatNum m s :=
      mul_left_cancel₀ (pow_ne_zero c (by norm_num)) hsum_3c
    have h3_true : (3 : ℤ) * (∑ s ∈ Finset.univ.filter (fun s : PrefixWord m ↦
          snocBool m s true ∈ A), injRatNum m s) =
        (3 : ℤ) * (∑ s ∈ Finset.univ.filter (fun s : PrefixWord m ↦
          snocBool m s true ∈ B), injRatNum m s) := by
      simp only [Finset.sum_filter, Finset.mul_sum]
      have hsub0 : (∑ s : PrefixWord m, ((α0 s + 2 * α1 s) - (β0 s + 2 * β1 s)) * injRatNum m s) =
          0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hsum_cancel, sub_self]
      have hrewrite :
          (∑ s : PrefixWord m, 3 * (if snocBool m s true ∈ A then injRatNum m s else 0)) -
            (∑ s : PrefixWord m, 3 * (if snocBool m s true ∈ B then injRatNum m s else 0)) =
            ∑ s : PrefixWord m, ((α0 s + 2 * α1 s) - (β0 s + 2 * β1 s)) * injRatNum m s := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hd := hdiff_eq s
        dsimp only [α0, α1, β0, β1] at hd ⊢
        split_ifs at hd ⊢ <;> omega
      rw [hsub0] at hrewrite
      linarith
    have htrue_finset : Finset.univ.filter (fun s : PrefixWord m ↦ snocBool m s true ∈ A) =
        Finset.univ.filter (fun s : PrefixWord m ↦ snocBool m s true ∈ B) :=
      injRatNum_subset_inj m _ _ (mul_left_cancel₀ (by norm_num) h3_true)
    have h1_eq : ∀ s : PrefixWord m, α1 s = β1 s := by
      intro s
      have hiff : snocBool m s true ∈ A ↔ snocBool m s true ∈ B := by
        have := Finset.ext_iff.mp htrue_finset s
        simpa using this
      simp [α1, β1, hiff]
    have h0_eq : ∀ s : PrefixWord m, α0 s = β0 s := by
      intro s; have := hdiff_eq s; have := h1_eq s; omega
    ext s'
    rcases (eq_snocBool_iff m (Preorder.frestrictLe₂ (π := fun _ ↦ Bool) m.le_succ s') s').mp rfl
      with h | h
    · rw [h]
      have := h0_eq (Preorder.frestrictLe₂ (π := fun _ ↦ Bool) m.le_succ s')
      dsimp only [α0, β0] at this
      split_ifs at this with hA hB hA'
      · exact iff_of_true hA hB
      · omega
      · omega
      · exact iff_of_false hA hA'
    · rw [h]
      have := h1_eq (Preorder.frestrictLe₂ (π := fun _ ↦ Bool) m.le_succ s')
      dsimp only [α1, β1] at this
      split_ifs at this with hA hB hA'
      · exact iff_of_true hA hB
      · omega
      · omega
      · exact iff_of_false hA hA'

/-- **Example 3.6** (`\label{exm:PN-homo-bad}`, existence): There exists a full, nonatomic Borel
probability measure $\mu$ on $2^{\mathbb{N}}$ whose values on clopen sets are rational and
injective on `TopologicalSpace.Clopens CantorSpace`. -/
theorem exists_clopen_injective_rat_measure :
    ∃ μ : ProbabilityMeasure CantorSpace,
      Measure.IsOpenPosMeasure (μ : Measure CantorSpace) ∧
      NullSingletonClass (μ : Measure CantorSpace) ∧
      clopenValuesSet μ ⊆ Set.range (Rat.cast : ℚ → ℝ) ∧
      Function.Injective fun U : TopologicalSpace.Clopens CantorSpace ↦
        (μ (U : Set CantorSpace) : ℝ≥0) := by
  classical
  let w : ∀ n, PrefixWord n → ℝ := fun n s ↦ (injRatNum n s : ℝ) / (injRatDenom n : ℝ)
  have hw_nonneg : ∀ n s, 0 ≤ w n s := fun n s ↦ by
    dsimp only [w]
    have h1 : (0 : ℝ) < (injRatNum n s : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (injRatNum_pos n s)
    have h2 : (0 : ℝ) < (injRatDenom n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (injRatDenom_pos n)
    exact div_nonneg h1.le h2.le
  have hw_sum : ∀ n, ∑ s : PrefixWord n, w n s = 1 := fun n ↦ by
    dsimp only [w]
    rw [← Finset.sum_div]
    have hnum : (∑ s : PrefixWord n, (injRatNum n s : ℝ)) = (injRatDenom n : ℝ) := by
      exact_mod_cast injRatNum_sum n
    have h2 : (injRatDenom n : ℝ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (injRatDenom_pos n)).ne'
    rw [hnum, div_self h2]
  have hw_coh : ∀ n s, w n s = w (n + 1) (snocBool n s false) + w (n + 1) (snocBool n s true) := by
    intro n s
    dsimp only [w]
    rw [← add_div]
    have hnum : (injRatNum (n + 1) (snocBool n s false) : ℝ) +
        (injRatNum (n + 1) (snocBool n s true) : ℝ) =
        ((3 : ℝ) ^ (Fintype.card (PrefixWord n) + 1)) * (injRatNum n s : ℝ) := by
      exact_mod_cast injRatNum_coh n s
    have hden : (injRatDenom (n + 1) : ℝ) =
        ((3 : ℝ) ^ (Fintype.card (PrefixWord n) + 1)) * (injRatDenom n : ℝ) := by
      simp [injRatDenom]
    have h3 : ((3 : ℝ) ^ (Fintype.card (PrefixWord n) + 1)) ≠ 0 := by positivity
    rw [hnum, hden, mul_div_mul_left _ _ h3]
  obtain ⟨μ, hμw⟩ := exists_measure_of_cylinder_weights w hw_nonneg hw_sum hw_coh
  have hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace) := by
    refine ⟨fun U hUo ⟨x, hxU⟩ ↦ ?_⟩
    obtain ⟨n, hcyl⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen hUo hxU
    let s : PrefixWord n := fun i ↦ x i.1
    have hsub : (prefixClopen n s : Set CantorSpace) ⊆ U := by
      refine Subset.trans (fun z hz ↦ ?_) hcyl
      rw [mem_prefixClopen_iff] at hz
      rw [PiNat.mem_wordCylinder_iff]
      intro i hi
      rw [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      exact hz ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt hi)⟩
    have hpos : 0 < clopenMeas μ (prefixClopen n s) := by
      rw [hμw n s]
      dsimp only [w]
      have h1 : (0 : ℝ) < (injRatNum n s : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (injRatNum_pos n s)
      have h2 : (0 : ℝ) < (injRatDenom n : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (injRatDenom_pos n)
      exact div_pos h1 h2
    have hle : (μ : Measure CantorSpace) (prefixClopen n s : Set CantorSpace) ≤
        (μ : Measure CantorSpace) U := measure_mono hsub
    intro h0
    rw [h0, nonpos_iff_eq_zero, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.coe_eq_zero] at hle
    have : clopenMeas μ (prefixClopen n s) = 0 := by
      change ((μ (prefixClopen n s : Set CantorSpace) : ℝ≥0) : ℝ) = 0
      simp [hle]
    linarith
  have hnonatom : NullSingletonClass (μ : Measure CantorSpace) := by
    refine ⟨fun x ↦ ?_⟩
    have hle_n : ∀ n : ℕ,
        (μ : Measure CantorSpace) {x} ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ (n + 1)) := by
      intro n
      have hsub : ({x} : Set CantorSpace) ⊆
          (prefixClopen n (fun i : Finset.Iic n ↦ x i.1) : Set CantorSpace) :=
        singleton_subset_iff.mpr ((mem_prefixClopen_iff n _ x).mpr fun _ ↦ rfl)
      refine (measure_mono hsub).trans ?_
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      change clopenMeas μ (prefixClopen n _) ≤ (2 / 3 : ℝ) ^ (n + 1)
      rw [hμw]
      exact injRat_le_pow n _
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 / 3 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [pow_succ] using h0.mul_const (2 / 3 : ℝ)
    exact le_bot_iff.mp (ge_of_tendsto' htend hle_n)
  have hrat : clopenValuesSet μ ⊆ Set.range (Rat.cast : ℚ → ℝ) := by
    rintro _ ⟨U, rfl⟩
    obtain ⟨N, hN⟩ := exists_prefixPartition_refines_clopen U
    let S : Finset (PrefixWord N) :=
      Finset.univ.filter (fun s ↦ (prefixClopen N s : Set CantorSpace) ⊆ (U : Set CantorSpace))
    have hsum := clopenMeas_eq_sum_prefix_of_refines μ hN
    refine ⟨∑ s ∈ S, ((injRatNum N s : ℚ) / (injRatDenom N : ℚ)), ?_⟩
    push_cast
    change _ = clopenMeas μ U
    rw [hsum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hμw N s]
  have href_mono : ∀ {M N : ℕ} (hMN : M ≤ N) (U : TopologicalSpace.Clopens CantorSpace),
      (∀ p : (prefixPartition M).cells,
        (p.1 : Set CantorSpace) ⊆ (U : Set CantorSpace) ∨
          Disjoint (p.1 : Set CantorSpace) (U : Set CantorSpace)) →
      ∀ p : (prefixPartition N).cells,
        (p.1 : Set CantorSpace) ⊆ (U : Set CantorSpace) ∨
          Disjoint (p.1 : Set CantorSpace) (U : Set CantorSpace) := by
    intro M N hMN U hM p
    obtain ⟨s, -, hps⟩ := Finset.mem_image.mp p.2
    rw [← hps]
    let s₀ : PrefixWord M := Preorder.frestrictLe₂ (π := fun _ ↦ Bool) hMN s
    have hsub : (prefixClopen N s : Set CantorSpace) ⊆ (prefixClopen M s₀ : Set CantorSpace) := by
      intro x hx
      rw [mem_prefixClopen_iff] at hx ⊢
      intro i
      exact hx ⟨i.1, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.2) hMN)⟩
    rcases hM ⟨prefixClopen M s₀, Finset.mem_image.mpr ⟨s₀, Finset.mem_univ s₀, rfl⟩⟩ with
      h1 | h2
    · exact Or.inl (hsub.trans h1)
    · exact Or.inr (h2.mono_left hsub)
  have hinj : Function.Injective fun U : TopologicalSpace.Clopens CantorSpace ↦
      (μ (U : Set CantorSpace) : ℝ≥0) := by
    intro U₁ U₂ heq
    obtain ⟨N₁, hN₁⟩ := exists_prefixPartition_refines_clopen U₁
    obtain ⟨N₂, hN₂⟩ := exists_prefixPartition_refines_clopen U₂
    let N := max N₁ N₂
    have h1 := href_mono (le_max_left N₁ N₂) U₁ hN₁
    have h2 := href_mono (le_max_right N₁ N₂) U₂ hN₂
    let A₁ : Finset (PrefixWord N) :=
      Finset.univ.filter (fun s ↦ (prefixClopen N s : Set CantorSpace) ⊆ (U₁ : Set CantorSpace))
    let A₂ : Finset (PrefixWord N) :=
      Finset.univ.filter (fun s ↦ (prefixClopen N s : Set CantorSpace) ⊆ (U₂ : Set CantorSpace))
    have hm1 := clopenMeas_eq_sum_prefix_of_refines μ h1
    have hm2 := clopenMeas_eq_sum_prefix_of_refines μ h2
    have hmr : clopenMeas μ U₁ = clopenMeas μ U₂ := congrArg NNReal.toReal heq
    rw [hm1, hm2] at hmr
    simp_rw [hμw] at hmr
    dsimp only [w] at hmr
    rw [← Finset.sum_div, ← Finset.sum_div] at hmr
    have hden_ne : (injRatDenom N : ℝ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (injRatDenom_pos N)).ne'
    have hsum_z : ∑ s ∈ A₁, injRatNum N s = ∑ s ∈ A₂, injRatNum N s := by
      have hmul : (∑ s ∈ A₁, (injRatNum N s : ℝ)) * (injRatDenom N : ℝ) =
          (∑ s ∈ A₂, (injRatNum N s : ℝ)) * (injRatDenom N : ℝ) :=
        (div_eq_div_iff hden_ne hden_ne).mp hmr
      exact_mod_cast mul_right_cancel₀ hden_ne hmul
    have hA_eq : A₁ = A₂ := injRatNum_subset_inj N A₁ A₂ hsum_z
    apply TopologicalSpace.Clopens.ext
    ext x
    let sx : PrefixWord N := fun i ↦ x i.1
    have hxsx : x ∈ (prefixClopen N sx : Set CantorSpace) :=
      (mem_prefixClopen_iff N sx x).mpr fun _ ↦ rfl
    have hmem_iff : ∀ (U : TopologicalSpace.Clopens CantorSpace)
        (hU : ∀ p : (prefixPartition N).cells,
          (p.1 : Set CantorSpace) ⊆ (U : Set CantorSpace) ∨
            Disjoint (p.1 : Set CantorSpace) (U : Set CantorSpace)),
        x ∈ (U : Set CantorSpace) ↔
          sx ∈ Finset.univ.filter (fun s ↦ (prefixClopen N s : Set CantorSpace) ⊆
            (U : Set CantorSpace)) := by
      intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hxU ↦ ?_, fun hsub ↦ hsub hxsx⟩
      rcases hU ⟨prefixClopen N sx, Finset.mem_image.mpr ⟨sx, Finset.mem_univ sx, rfl⟩⟩ with
        hsub | hdisj
      · exact hsub
      · exact absurd hxU (Set.disjoint_left.mp hdisj hxsx)
    rw [hmem_iff U₁ h1, hmem_iff U₂ h2]
    change sx ∈ A₁ ↔ sx ∈ A₂
    rw [hA_eq]
  exact ⟨μ, hfull, hnonatom, hrat, hinj⟩

/-- **Example 3.6** (`\label{exm:PN-homo-bad}`, rigidity): Any full nonatomic Borel probability
measure on $2^{\mathbb{N}}$ that is injective on clopen sets (in particular, the rational-valued
measure from `exists_clopen_injective_rat_measure`) is ultrahomogeneous, has trivial automorphism
group $\mathrm{Homeo}(2^{\mathbb{N}}, \mu) = \{1\}$, and is neither maximal nor good. -/
theorem example_ultrahomogeneous_trivial_homeo
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hnonatom : NullSingletonClass (μ : Measure CantorSpace))
    (hinj : Function.Injective fun U : TopologicalSpace.Clopens CantorSpace ↦
      (μ (U : Set CantorSpace) : ℝ≥0)) :
    IsUltrahomogeneousMeasure μ ∧
      MeasurePreservingHomeo μ = ⊥ ∧
      ¬ IsMaximalMeasure μ ∧
      ¬ IsGoodMeasure μ := by
  have hult : IsUltrahomogeneousMeasure μ := by
    refine ⟨hfull, fun P R f hf ↦ ?_⟩
    refine ⟨1, fun p ↦ ?_⟩
    have hcell : p.1 = (f p).1 := hinj (hf p)
    ext x
    simp [hcell]
  have htriv : MeasurePreservingHomeo μ = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro φ hφ
    by_contra hne
    have hex : ∃ x : CantorSpace, φ x ≠ x := by
      by_contra hall; push Not at hall; exact hne (Homeomorph.ext hall)
    obtain ⟨x, hx⟩ := hex
    obtain ⟨U₀, V₀, hUo, hVo, hφxU₀, hxV₀, hdisj⟩ := t2_separation hx
    have hopen : IsOpen (V₀ ∩ φ ⁻¹' U₀) := hVo.inter (hUo.preimage φ.continuous)
    obtain ⟨n, hcyl⟩ :=
      PiNat.exists_prefix_wordCylinder_subset_of_isOpen hopen ⟨hxV₀, show x ∈ φ ⁻¹' U₀ from hφxU₀⟩
    let U : TopologicalSpace.Clopens CantorSpace :=
      ⟨PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i), PiNat.isClopen_wordCylinder _⟩
    have hxU : x ∈ (U : Set CantorSpace) := by
      change x ∈ PiNat.wordCylinder _; rw [PiNat.mem_wordCylinder_iff]; intro i _; simp
    let V : TopologicalSpace.Clopens CantorSpace := pullClopenCont φ.symm.continuous U
    have hV_eq :
        (V : Set CantorSpace) = (φ : CantorSpace → CantorSpace) '' (U : Set CantorSpace) := by
      ext y
      change φ.symm y ∈ (U : Set CantorSpace) ↔ ∃ z ∈ (U : Set CantorSpace), φ z = y
      exact ⟨fun hy ↦ ⟨φ.symm y, hy, φ.apply_symm_apply y⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
    have hmeas_eq : μ (V : Set CantorSpace) = μ (U : Set CantorSpace) := by
      rw [← ENNReal.coe_inj, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact (mem_measurePreservingHomeo_iff_forall_clopens.mp
        ((MeasurePreservingHomeo μ).inv_mem hφ)) U
    have hUV : V = U := hinj hmeas_eq
    have hxV : x ∈ (V : Set CantorSpace) := by rw [hUV]; exact hxU
    rw [hV_eq] at hxV
    rcases hxV with ⟨z, hzU, hzx⟩
    have hz_in := hcyl (show z ∈ PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i) from hzU)
    exact Set.disjoint_left.mp hdisj (hzx ▸ hz_in.2) hxV₀
  have hnot_good : ¬ IsGoodMeasure μ := by
    intro hgood
    let U : TopologicalSpace.Clopens CantorSpace := prefixClopen 0 (fun _ ↦ false)
    have hUne : (U : Set CantorSpace).Nonempty := PiNat.wordCylinder_nonempty _
    have hUcne : ((Uᶜ : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace).Nonempty := by
      refine ⟨fun _ ↦ true, ?_⟩
      change ¬ ((fun _ : ℕ ↦ true) ∈ (U : Set CantorSpace))
      rw [mem_prefixClopen_iff, not_forall]
      exact ⟨⟨0, Finset.mem_Iic.mpr le_rfl⟩, by decide⟩
    have hpos1 : 0 < clopenMeas μ U := clopenMeas_pos_of_nonempty hfull hUne
    have hpos2 : 0 < clopenMeas μ Uᶜ := clopenMeas_pos_of_nonempty hfull hUcne
    obtain ⟨w, hwV, hw0, hwlt⟩ :=
      (isGroupLike_clopenValuesSet hgood).exists_mem_Ioo le_rfl (lt_min hpos1 hpos2)
        (min_le_of_left_le (clopenMeas_le_one μ U))
    obtain ⟨W₀, hW₀⟩ := hwV
    have hW₀' : clopenMeas μ W₀ = w := hW₀
    obtain ⟨A, hAU, hAW⟩ := hgood.2.2 W₀ U
      (by change clopenMeas μ W₀ < clopenMeas μ U; linarith [lt_min_iff.mp hwlt, hW₀'])
    obtain ⟨B, hBUc, hBW⟩ := hgood.2.2 W₀ Uᶜ
      (by change clopenMeas μ W₀ < clopenMeas μ Uᶜ; linarith [lt_min_iff.mp hwlt, hW₀'])
    have hAB : A = B := hinj (hAW.trans hBW.symm)
    have hAne : (A : Set CantorSpace).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      have hAbot : A = ⊥ := TopologicalSpace.Clopens.ext hemp
      have hA0 : clopenMeas μ A = 0 := by simp [hAbot]
      have hAw : clopenMeas μ A = w := (congrArg NNReal.toReal hAW).trans hW₀'
      linarith
    obtain ⟨y, hyA⟩ := hAne
    have hyU : y ∈ (U : Set CantorSpace) := hAU hyA
    have hyB : y ∈ (B : Set CantorSpace) := hAB ▸ hyA
    exact hBUc hyB hyU
  have hnot_max : ¬ IsMaximalMeasure μ := by
    intro hmax
    have hsub : HasSubsetCondition μ := by
      intro A B hlt
      change clopenMeas μ A < clopenMeas μ B at hlt
      by_cases hA0 : clopenMeas μ A = 0
      · have hAbot : A = ⊥ := (clopenMeas_eq_zero_iff hfull A).mp hA0
        exact ⟨⊥, Set.empty_subset _, by simp [hAbot]⟩
      · by_cases hB1 : clopenMeas μ B = 1
        · have hBc0 : clopenMeas μ Bᶜ = 0 := by linarith [clopenMeas_compl μ B]
          have hBcbot : Bᶜ = ⊥ := (clopenMeas_eq_zero_iff hfull Bᶜ).mp hBc0
          have hBtop : B = ⊤ := compl_eq_bot.mp hBcbot
          exact ⟨A, by simp [hBtop], rfl⟩
        · have hApos : 0 < clopenMeas μ A :=
            lt_of_le_of_ne (clopenMeas_nonneg μ A) (Ne.symm hA0)
          have hBcpos : 0 < clopenMeas μ Bᶜ := by
            have hBlt : clopenMeas μ B < 1 := lt_of_le_of_ne (clopenMeas_le_one μ B) hB1
            have hBc := clopenMeas_compl μ B
            linarith
          let v : Fin 3 → ℝ := ![clopenMeas μ A, clopenMeas μ B - clopenMeas μ A, clopenMeas μ Bᶜ]
          have hv_mem : ∀ i : Fin 3, v i ∈ clopenValuesSet μ ∧ 0 < v i := by
            intro i
            fin_cases i
            · exact ⟨apply_clopens_mem_clopenValuesSet μ A, hApos⟩
            · refine ⟨?_, sub_pos.mpr hlt⟩
              have habs : |clopenMeas μ B - clopenMeas μ A| = clopenMeas μ B - clopenMeas μ A :=
                abs_of_pos (sub_pos.mpr hlt)
              dsimp only [v, Matrix.cons_val_one, Matrix.cons_val_zero]
              rw [← habs]
              exact hmax.2 _ (apply_clopens_mem_clopenValuesSet μ B) _
                (apply_clopens_mem_clopenValuesSet μ A)
            · exact ⟨apply_clopens_mem_clopenValuesSet μ Bᶜ, hBcpos⟩
          have hv_sum : ∑ i : Fin 3, v i = 1 := by
            simp [Fin.sum_univ_three, v, clopenMeas_compl]
          obtain ⟨P, e, he⟩ := hmax.1 3 v (by omega) hv_mem hv_sum
          let c₀ : TopologicalSpace.Clopens CantorSpace := (e 0).1
          let c₁ : TopologicalSpace.Clopens CantorSpace := (e 1).1
          have hdisj : Disjoint (c₀ : Set CantorSpace) (c₁ : Set CantorSpace) :=
            P.pairwiseDisjoint (e 0).2 (e 1).2 (Subtype.coe_ne_coe.mpr (e.injective.ne (by decide)))
          have hmeas_sup : clopenMeas μ (c₀ ⊔ c₁) = clopenMeas μ B := by
            rw [clopenMeas_sup_of_disjoint μ hdisj]
            have h0 : clopenMeas μ c₀ = v 0 := he 0
            have h1 : clopenMeas μ c₁ = v 1 := he 1
            simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
            linarith
          have hsup_eq : c₀ ⊔ c₁ = B := hinj (NNReal.coe_inj.mp hmeas_sup)
          have hc₀_sub : (c₀ : Set CantorSpace) ⊆ (B : Set CantorSpace) := by
            rw [← hsup_eq]
            exact Set.subset_union_left
          exact ⟨c₀, hc₀_sub, NNReal.coe_inj.mp (he 0)⟩
    exact hnot_good ⟨hfull, hnonatom, hsub⟩
  exact ⟨hult, htriv, hnot_max, hnot_good⟩

end Example36

end Papers.arxiv_2501_17098
