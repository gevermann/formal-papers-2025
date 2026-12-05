module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Sonoda, Kazumi Kasaura, Yuma Mizuno,
   Kei Tsukamoto, Naoto Onda, "Lean Formalization of Generalization Error Bound by Rademacher
   Complexity and Dudley's Entropy Integral", arXiv:2503.19605 (v5),
   https://arxiv.org/abs/2503.19605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19605.Defs
import TauCeti.Probability.McDiarmid.Basic

/-!
# McDiarmid Concentration and Separable Generalization Bounds

Formalizes the bounded-differences property of the uniform deviation functional, McDiarmid's
concentration inequality on finite i.i.d. product spaces, the high-probability Rademacher
generalization bound for countable function families, the countable dense reduction for separable
first-countable parameter spaces (including dominated continuity of expectations), and companion
PAC $\delta$-form generalization bounds, all proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.19605».uniformDeviation_bounded_difference`: replacing one sample entry
  changes `uniformDeviation n f μ X S` by at most `(n : ℝ)⁻¹ * 2 * b`.
- `Papers.«arxiv-2503.19605».mcdiarmid_inequality`: McDiarmid's bounded-differences tail bound on
  finite product probability spaces `Measure.pi (fun _ : Fin n ↦ μ)`.
- `Papers.«arxiv-2503.19605».uniformDeviation_sub_expectation_tail_bound`: concentration of
  `uniformDeviation n f μ X (X ∘ ω)` around its mean via `mcdiarmid_inequality`.
- `Papers.«arxiv-2503.19605».uniform_deviation_tail_bound_countable_of_pos`: Rademacher tail
  bound `ℙ(2 ℜₙ + ε ≤ UDₙ) ≤ exp(-ε² n / (2 b²))` for countable index sets `ι`.
- `Papers.«arxiv-2503.19605».separableSpaceSup_eq_real`: supremum of a continuous real-valued
  function on a nonempty separable topological space equals its supremum along `denseSeq`.
- `Papers.«arxiv-2503.19605».continuous_integral_of_dominated`: continuity of
  `i ↦ ∫ ω', f i (X ω') ∂μ` under uniform boundedness and first countability.
- `Papers.«arxiv-2503.19605».empiricalRademacherComplexity_eq_denseSeq`,
  `Papers.«arxiv-2503.19605».rademacherComplexity_eq_denseSeq`,
  `Papers.«arxiv-2503.19605».uniformDeviation_eq_denseSeq`: invariance of complexities and uniform
  deviation under restriction to `TopologicalSpace.denseSeq ι`.
- `Papers.«arxiv-2503.19605».uniform_deviation_tail_bound_separable_of_pos`: Rademacher tail
  bound for separable, first-countable parameter spaces `ι` with coordinatewise continuous `f`.
- `Papers.«arxiv-2503.19605».uniform_deviation_pac_bound_countable`,
  `Papers.«arxiv-2503.19605».uniform_deviation_pac_bound_separable`: companion PAC $\delta$-form
  high-probability generalization bounds.

## Source correspondence

Corresponds to `main-itp2026camera.tex` (Sections 1, 4, and 7):
- `uniformDeviation_bounded_difference` (Section 4)
- `mcdiarmid_inequality` (Sections 4 and 7)
- `uniform_deviation_tail_bound_countable_of_pos` (Section 4)
- `separableSpaceSup_eq_real` (Section 4)
- `continuous_integral_of_dominated` (Sections 4 and 7)
- `empiricalRademacherComplexity_eq_denseSeq`, `rademacherComplexity_eq_denseSeq`,
  `uniformDeviation_eq_denseSeq` (Section 4)
- `uniform_deviation_tail_bound_separable_of_pos` (Section 4)
- `uniform_deviation_pac_bound_countable`, `uniform_deviation_pac_bound_separable` (Section 1)
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2503_19605

/-! ### 1. Bounded-Differences Property of Uniform Deviation -/

/-- One-sided bounded-differences estimate for `uniformDeviation` when two samples agree outside
coordinate `i`. -/
private theorem uniformDeviation_sub_le_of_eq_off_coord
    {ι α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (f : ι → α → ℝ) (X : Ω → α) {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ i z, |f i z| ≤ b)
    (i : Fin n) {S₁ S₂ : Fin n → α} (hagree : ∀ k : Fin n, k ≠ i → S₁ k = S₂ k) :
    uniformDeviation n f μ X S₁ - uniformDeviation n f μ X S₂ ≤ (n : ℝ)⁻¹ * 2 * b := by
  have hc_nonneg : 0 ≤ (n : ℝ)⁻¹ * 2 * b := by positivity
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [uniformDeviation_def, hc_nonneg]
  let a : ι → ℝ := fun j ↦ |(n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₁ k) - ∫ ω', f j (X ω') ∂μ|
  let a' : ι → ℝ := fun j ↦ |(n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₂ k) - ∫ ω', f j (X ω') ∂μ|
  have hpoint : ∀ j : ι, a j ≤ a' j + (n : ℝ)⁻¹ * 2 * b := by
    intro j
    have hdiff : a j - a' j ≤
        |((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₁ k) - ∫ ω', f j (X ω') ∂μ) -
          ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₂ k) - ∫ ω', f j (X ω') ∂μ)| :=
      abs_sub_abs_le_abs_sub _ _
    have hsum :
        ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₁ k) - ∫ ω', f j (X ω') ∂μ) -
          ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₂ k) - ∫ ω', f j (X ω') ∂μ) =
        (n : ℝ)⁻¹ * (f j (S₁ i) - f j (S₂ i)) := by
      have hsub_sum :
          ∑ k : Fin n, f j (S₁ k) - ∑ k : Fin n, f j (S₂ k) = f j (S₁ i) - f j (S₂ i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_single i (fun k _ hk ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
        rw [hagree k hk, sub_self]
      calc
        ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₁ k) - ∫ ω', f j (X ω') ∂μ) -
            ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₂ k) - ∫ ω', f j (X ω') ∂μ)
          = (n : ℝ)⁻¹ * (∑ k : Fin n, f j (S₁ k) - ∑ k : Fin n, f j (S₂ k)) := by ring
        _ = (n : ℝ)⁻¹ * (f j (S₁ i) - f j (S₂ i)) := by rw [hsub_sum]
    have habs_bound : |(n : ℝ)⁻¹ * (f j (S₁ i) - f j (S₂ i))| ≤ (n : ℝ)⁻¹ * 2 * b := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc
        (n : ℝ)⁻¹ * |f j (S₁ i) - f j (S₂ i)|
          ≤ (n : ℝ)⁻¹ * (|f j (S₁ i)| + |f j (S₂ i)|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ ≤ (n : ℝ)⁻¹ * (b + b) :=
              mul_le_mul_of_nonneg_left (add_le_add (hf' j (S₁ i)) (hf' j (S₂ i)))
                (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = (n : ℝ)⁻¹ * 2 * b := by ring
    linarith [hdiff.trans_eq (congrArg abs hsum)]
  rw [uniformDeviation_def, uniformDeviation_def]
  change (⨆ j, a j) - (⨆ j, a' j) ≤ (n : ℝ)⁻¹ * 2 * b
  by_cases hBdd' : BddAbove (Set.range a')
  · have hsup_nonneg : 0 ≤ (⨆ j, a' j) + (n : ℝ)⁻¹ * 2 * b :=
      add_nonneg (le_ciSup_of_le hBdd' (Classical.arbitrary ι) (abs_nonneg _)) hc_nonneg
    have hsup_le : (⨆ j, a j) ≤ (⨆ j, a' j) + (n : ℝ)⁻¹ * 2 * b :=
      Real.iSup_le (fun j ↦ (hpoint j).trans (add_le_add_left (le_ciSup hBdd' j) _)) hsup_nonneg
    linarith
  · have hNotBdd : ¬ BddAbove (Set.range a) := by
      rintro ⟨M, hM⟩
      refine hBdd' ⟨M + (n : ℝ)⁻¹ * 2 * b, ?_⟩
      rintro _ ⟨j, rfl⟩
      have hjM : a j ≤ M := hM (Set.mem_range_self j)
      have hdiff' : a' j - a j ≤ (n : ℝ)⁻¹ * 2 * b := by
        have h1 : a' j - a j ≤
            |((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₂ k) - ∫ ω', f j (X ω') ∂μ) -
              ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₁ k) - ∫ ω', f j (X ω') ∂μ)| :=
          abs_sub_abs_le_abs_sub _ _
        have h2 :
            |((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₂ k) - ∫ ω', f j (X ω') ∂μ) -
              ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₁ k) - ∫ ω', f j (X ω') ∂μ)| =
            |((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₁ k) - ∫ ω', f j (X ω') ∂μ) -
              ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₂ k) - ∫ ω', f j (X ω') ∂μ)| :=
          abs_sub_comm _ _
        have h3 :
            |((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₁ k) - ∫ ω', f j (X ω') ∂μ) -
              ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₂ k) - ∫ ω', f j (X ω') ∂μ)| ≤
            (n : ℝ)⁻¹ * 2 * b := by
          have hsum' :
              ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₁ k) - ∫ ω', f j (X ω') ∂μ) -
                ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₂ k) - ∫ ω', f j (X ω') ∂μ) =
              (n : ℝ)⁻¹ * (f j (S₁ i) - f j (S₂ i)) := by
            have hsub_sum :
                ∑ k : Fin n, f j (S₁ k) - ∑ k : Fin n, f j (S₂ k) = f j (S₁ i) - f j (S₂ i) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_eq_single i (fun k _ hk ↦ ?_)
                (fun hi ↦ absurd (Finset.mem_univ i) hi)
              rw [hagree k hk, sub_self]
            calc
              ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₁ k) - ∫ ω', f j (X ω') ∂μ) -
                  ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (S₂ k) - ∫ ω', f j (X ω') ∂μ)
                = (n : ℝ)⁻¹ * (∑ k : Fin n, f j (S₁ k) - ∑ k : Fin n, f j (S₂ k)) := by ring
              _ = (n : ℝ)⁻¹ * (f j (S₁ i) - f j (S₂ i)) := by rw [hsub_sum]
          rw [hsum', abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          calc
            (n : ℝ)⁻¹ * |f j (S₁ i) - f j (S₂ i)|
              ≤ (n : ℝ)⁻¹ * (|f j (S₁ i)| + |f j (S₂ i)|) :=
                  mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
            _ ≤ (n : ℝ)⁻¹ * (b + b) :=
                  mul_le_mul_of_nonneg_left (add_le_add (hf' j (S₁ i)) (hf' j (S₂ i)))
                    (inv_nonneg.mpr (Nat.cast_nonneg n))
            _ = (n : ℝ)⁻¹ * 2 * b := by ring
        linarith
      linarith
    rw [Real.iSup_of_not_bddAbove hNotBdd, Real.iSup_of_not_bddAbove hBdd', sub_self]
    exact hc_nonneg

/-- Changing a single sample entry `S i` to `x'` changes `uniformDeviation n f μ X S` by at most
`(n : ℝ)⁻¹ * 2 * b` when `|f i z| ≤ b` uniformly. -/
theorem uniformDeviation_bounded_difference
    {ι α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (f : ι → α → ℝ) (X : Ω → α) (hn : 0 < n)
    {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ i z, |f i z| ≤ b)
    (i : Fin n) (S : Fin n → α) (x' : α) :
    |uniformDeviation n f μ X S - uniformDeviation n f μ X (Function.update S i x')| ≤
      (n : ℝ)⁻¹ * 2 * b := by
  have _ := hn
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · exact uniformDeviation_sub_le_of_eq_off_coord f X hb hf' i
      (fun k hk ↦ (Function.update_of_ne hk x' S).symm)
  · exact uniformDeviation_sub_le_of_eq_off_coord f X hb hf' i
      (fun k hk ↦ Function.update_of_ne hk x' S)

/-! ### 2. McDiarmid's Inequality and Countable Rademacher Tail Bound -/

/-- **McDiarmid's bounded-differences inequality** on a finite i.i.d. product space
`Measure.pi (fun _ : Fin n ↦ μ)`: if `g` is measurable and changing coordinate `i` alters `g`
by at most `c ≥ 0`, then `ℙ(g(ω) - 𝔼[g] ≥ ε) ≤ exp(-2 ε² / (n c²))` for all `ε ≥ 0`. -/
theorem mcdiarmid_inequality
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : (Fin n → Ω) → ℝ) (hg : Measurable g)
    {c : ℝ} (hc : 0 ≤ c)
    (hosc : ∀ (ω : Fin n → Ω) (i : Fin n) (x' : Ω), |g (Function.update ω i x') - g ω| ≤ c)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((Measure.pi fun _ : Fin n ↦ μ)
      {ω | ε ≤ g ω - ∫ y, g y ∂Measure.pi (fun _ : Fin n ↦ μ)}).toReal ≤
      Real.exp (-2 * ε ^ 2 / ((n : ℝ) * c ^ 2)) := by
  have hsub :=
    (TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin
      (fun _ : Fin n ↦ μ) g hg c hosc).measure_ge_le hε
  rw [Measure.real_def] at hsub
  refine hsub.trans_eq ?_
  congr 1
  have hvar :
      2 * (((n : ℝ≥0) * (c.toNNReal / 2) ^ 2 : ℝ≥0) : ℝ) = (n : ℝ) * c ^ 2 / 2 := by
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, Real.coe_toNNReal c hc,
      NNReal.coe_natCast, NNReal.coe_ofNat]
    ring
  rw [hvar, div_div_eq_mul_div]
  ring

/-- Measurability of `ω ↦ uniformDeviation n f μ X (X ∘ ω)` for countable `ι`. -/
private lemma measurable_uniformDeviation_comp
    {ι α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {n : ℕ} (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i))
    (X : Ω → α) (hX : Measurable X) :
    Measurable (fun ω : Fin n → Ω ↦ uniformDeviation n f μ X (X ∘ ω)) := by
  simp_rw [uniformDeviation_def]
  refine Measurable.iSup fun i ↦ ?_
  have hterm : ∀ k : Fin n, Measurable (fun ω : Fin n → Ω ↦ f i (X (ω k))) := fun k ↦
    (hf i).comp (hX.comp (measurable_pi_apply k))
  fun_prop

/-- Concentration of `uniformDeviation n f μ X (X ∘ ω)` around its expectation via
`mcdiarmid_inequality` and `uniformDeviation_bounded_difference`. -/
theorem uniformDeviation_sub_expectation_tail_bound
    {ι α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i))
    (X : Ω → α) (hX : Measurable X)
    {b : ℝ} (hb : 0 < b) (hf' : ∀ i x, |f i x| ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((Measure.pi fun _ : Fin n ↦ μ)
      {ω | ε ≤ uniformDeviation n f μ X (X ∘ ω) -
        ∫ y, uniformDeviation n f μ X (X ∘ y) ∂Measure.pi (fun _ : Fin n ↦ μ)}).toReal ≤
      Real.exp (- ε ^ 2 * (n : ℝ) / (2 * b ^ 2)) := by
  classical
  have hc : 0 ≤ (n : ℝ)⁻¹ * 2 * b := by positivity
  have hosc : ∀ (ω : Fin n → Ω) (i : Fin n) (x' : Ω),
      |uniformDeviation n f μ X (X ∘ Function.update ω i x') -
        uniformDeviation n f μ X (X ∘ ω)| ≤ (n : ℝ)⁻¹ * 2 * b := by
    intro ω i x'
    have hcomp : X ∘ Function.update ω i x' = Function.update (X ∘ ω) i (X x') := by
      funext k
      by_cases hk : k = i <;> simp [hk]
    rw [hcomp, abs_sub_comm]
    exact uniformDeviation_bounded_difference f X hn hb.le hf' i (X ∘ ω) (X x')
  refine (mcdiarmid_inequality μ (fun ω ↦ uniformDeviation n f μ X (X ∘ ω))
    (measurable_uniformDeviation_comp f hf X hX) hc hosc hε).trans_eq ?_
  congr 1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb_ne : b ≠ 0 := hb.ne'
  field_simp

/-- Symmetrization expectation bound `𝔼[UDₙ] ≤ 2 ℜₙ` for countable bounded families. -/
private lemma integral_uniformDeviation_le_two_mul_rademacherComplexity
    {ι α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i))
    (X : Ω → α) (hX : Measurable X)
    {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ i x, |f i x| ≤ b) :
    ∫ y : Fin n → Ω, uniformDeviation n f μ X (X ∘ y) ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      2 * rademacherComplexity n f μ X := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hmeas_range : ∀ g ∈ Set.range f, Measurable g := forall_mem_range.mpr hf
  have hbdd_range : ∀ g ∈ Set.range f, ∀ z, |g z| ≤ b := forall_mem_range.mpr hf'
  have hsym := ProbabilityTheory.integral_empiricalSupDiscrepancy_le_two_mul_of_bdd
    (μ.map X) (Set.countable_range f) hmeas_range hb hbdd_range (κ := Fin n)
  let φ : (Fin n → Ω) → (Fin n → α) := fun ω ↦ X ∘ ω
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun k ↦ hX.comp (measurable_pi_apply k)
  have hmap : Measure.pi (fun _ : Fin n ↦ μ.map X) =
      (Measure.pi (fun _ : Fin n ↦ μ)).map φ :=
    (Measure.pi_map_pi fun _ : Fin n ↦ hX.aemeasurable).symm
  have hint_eq :
      ∫ S : Fin n → α,
        ProbabilityTheory.empiricalSupDiscrepancy (μ.map X) (Set.range f) S
          ∂Measure.pi (fun _ : Fin n ↦ μ.map X) =
      ∫ y : Fin n → Ω, uniformDeviation n f μ X (X ∘ y) ∂Measure.pi (fun _ : Fin n ↦ μ) := by
    rw [hmap]
    refine (integral_map hφ_meas.aemeasurable
      (ProbabilityTheory.measurable_empiricalSupDiscrepancy
        (μ.map X) (Set.countable_range f) hmeas_range).aestronglyMeasurable).trans ?_
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact (uniformDeviation_eq_empiricalSupDiscrepancy μ n f hf X hX (X ∘ y)).symm
  rw [hint_eq, ← rademacherComplexity_eq_absPopulationRademacherComplexity μ n f hf X hX] at hsym
  exact hsym

/-- High-probability Rademacher generalization bound for countable function families:
`ℙ(2 ℜₙ + ε ≤ UDₙ) ≤ exp(-ε² n / (2 b²))` for all `ε ≥ 0`. -/
theorem uniform_deviation_tail_bound_countable_of_pos
    {ι α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i))
    (X : Ω → α) (hX : Measurable X)
    {b : ℝ} (hb : 0 < b) (hf' : ∀ i x, |f i x| ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((Measure.pi fun _ : Fin n ↦ μ)
      {ω | 2 * rademacherComplexity n f μ X + ε ≤
        uniformDeviation n f μ X (X ∘ ω)}).toReal ≤
      Real.exp (- ε ^ 2 * (n : ℝ) / (2 * b ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero]
    have hle1 :
        (Measure.pi fun _ : Fin 0 ↦ μ)
          {ω | 2 * rademacherComplexity 0 f μ X + ε ≤
            uniformDeviation 0 f μ X (X ∘ ω)} ≤ 1 :=
      (measure_mono (μ := Measure.pi fun _ : Fin 0 ↦ μ) (Set.subset_univ _)).trans_eq
        (by rw [Measure.pi_univ]; simp)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans_eq ENNReal.toReal_one
  have hsym :=
    integral_uniformDeviation_le_two_mul_rademacherComplexity (μ := μ) hn f hf X hX hb.le hf'
  have hsub :
      {ω : Fin n → Ω | 2 * rademacherComplexity n f μ X + ε ≤ uniformDeviation n f μ X (X ∘ ω)} ⊆
        {ω : Fin n → Ω | ε ≤ uniformDeviation n f μ X (X ∘ ω) -
          ∫ y, uniformDeviation n f μ X (X ∘ y) ∂Measure.pi (fun _ : Fin n ↦ μ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  exact (ENNReal.toReal_mono (measure_ne_top (Measure.pi fun _ : Fin n ↦ μ) _)
    (measure_mono hsub)).trans
    (uniformDeviation_sub_expectation_tail_bound hn f hf X hX hb hf' hε)

/-! ### 3. Separable Space Reduction and Dominated Continuity -/

/-- For a continuous real-valued function `g` on a nonempty separable topological space `X`, the
supremum over `X` equals the supremum along `TopologicalSpace.denseSeq X`. -/
theorem separableSpaceSup_eq_real
    {X : Type*} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
    {g : X → ℝ} (hg : Continuous g) :
    ⨆ x : X, g x = ⨆ k : ℕ, g (TopologicalSpace.denseSeq X k) := by
  by_cases hBdd : BddAbove (Set.range g)
  · have hBdd_seq : BddAbove (Set.range (fun k : ℕ ↦ g (TopologicalSpace.denseSeq X k))) :=
      hBdd.mono (Set.range_comp_subset_range (TopologicalSpace.denseSeq X) g)
    refine le_antisymm ?_ (ciSup_le fun k ↦ le_ciSup hBdd (TopologicalSpace.denseSeq X k))
    refine ciSup_le fun x ↦ ?_
    have hmem_clos : g x ∈ closure (g '' Set.range (TopologicalSpace.denseSeq X)) :=
      hg.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq X) ⟨x, rfl⟩
    have hsub_Iic :
        g '' Set.range (TopologicalSpace.denseSeq X) ⊆
          Set.Iic (⨆ k : ℕ, g (TopologicalSpace.denseSeq X k)) := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact le_ciSup hBdd_seq k
    exact isClosed_Iic.closure_subset_iff.mpr hsub_Iic hmem_clos
  · have hNotBdd_seq : ¬ BddAbove (Set.range (fun k : ℕ ↦ g (TopologicalSpace.denseSeq X k))) := by
      rintro ⟨M, hM⟩
      refine hBdd ⟨M, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hmem_clos : g x ∈ closure (g '' Set.range (TopologicalSpace.denseSeq X)) :=
        hg.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq X) ⟨x, rfl⟩
      have hsub_Iic : g '' Set.range (TopologicalSpace.denseSeq X) ⊆ Set.Iic M := by
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact hM (Set.mem_range_self k)
      exact isClosed_Iic.closure_subset_iff.mpr hsub_Iic hmem_clos
    rw [Real.iSup_of_not_bddAbove hBdd, Real.iSup_of_not_bddAbove hNotBdd_seq]

/-- Dominated continuity of the population expectation `i ↦ ∫ ω', f i (X ω') ∂μ` when `ι` is
first-countable, `i ↦ f i x` is continuous for every `x`, and `|f i x| ≤ b` uniformly. -/
theorem continuous_integral_of_dominated
    {ι α Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace ι] [FirstCountableTopology ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : ι → α → ℝ) (X : Ω → α) (hf : ∀ i, Measurable (f i ∘ X))
    {b : ℝ} (hf' : ∀ i x, |f i x| ≤ b)
    (hf'' : ∀ x : α, Continuous fun i ↦ f i x) :
    Continuous fun i ↦ ∫ ω', f i (X ω') ∂μ :=
  MeasureTheory.continuous_of_dominated
    (fun i ↦ (hf i).aestronglyMeasurable)
    (fun i ↦ ae_of_all μ fun ω' ↦ (Real.norm_eq_abs _).trans_le (hf' i (X ω')))
    (integrable_const b)
    (ae_of_all μ fun ω' ↦ hf'' (X ω'))

/-- Empirical Rademacher complexity over a nonempty separable index space `ι` agrees with that of
the countable subfamily `f ∘ TopologicalSpace.denseSeq ι` when `i ↦ f i x` is continuous. -/
theorem empiricalRademacherComplexity_eq_denseSeq
    {ι α : Type*} [TopologicalSpace ι] [SeparableSpace ι] [Nonempty ι]
    (n : ℕ) (f : ι → α → ℝ) (hf'' : ∀ x : α, Continuous fun i ↦ f i x)
    (S : Fin n → α) :
    empiricalRademacherComplexity n f S =
      empiricalRademacherComplexity n (f ∘ TopologicalSpace.denseSeq ι) S := by
  rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_def]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcont : Continuous fun i : ι ↦
      |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (S k)| := by
    have hterm : ∀ k : Fin n, Continuous fun i : ι ↦ f i (S k) := fun k ↦ hf'' (S k)
    fun_prop
  exact separableSpaceSup_eq_real hcont

/-- Expected Rademacher complexity over a nonempty separable index space `ι` agrees with that of
the countable subfamily `f ∘ TopologicalSpace.denseSeq ι` when `i ↦ f i x` is continuous. -/
theorem rademacherComplexity_eq_denseSeq
    {ι α Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace ι] [SeparableSpace ι] [Nonempty ι]
    (n : ℕ) (f : ι → α → ℝ) (μ : Measure Ω) (X : Ω → α)
    (hf'' : ∀ x : α, Continuous fun i ↦ f i x) :
    rademacherComplexity n f μ X =
      rademacherComplexity n (f ∘ TopologicalSpace.denseSeq ι) μ X := by
  simp_rw [rademacherComplexity_def, empiricalRademacherComplexity_eq_denseSeq n f hf'']

/-- Uniform deviation over a nonempty separable, first-countable index space `ι` agrees with
that of the countable subfamily `f ∘ TopologicalSpace.denseSeq ι` when `f` is uniformly bounded
and continuous in `i`. -/
theorem uniformDeviation_eq_denseSeq
    {ι α Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace ι] [SeparableSpace ι] [FirstCountableTopology ι] [Nonempty ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (n : ℕ) (f : ι → α → ℝ) (X : Ω → α)
    (hf : ∀ i, Measurable (f i ∘ X))
    {b : ℝ} (hf' : ∀ i x, |f i x| ≤ b)
    (hf'' : ∀ x : α, Continuous fun i ↦ f i x)
    (S : Fin n → α) :
    uniformDeviation n f μ X S =
      uniformDeviation n (f ∘ TopologicalSpace.denseSeq ι) μ X S := by
  rw [uniformDeviation_def, uniformDeviation_def]
  have hcont : Continuous fun i : ι ↦
      |(n : ℝ)⁻¹ * ∑ k : Fin n, f i (S k) - ∫ ω', f i (X ω') ∂μ| := by
    have hterm : ∀ k : Fin n, Continuous fun i : ι ↦ f i (S k) := fun k ↦ hf'' (S k)
    have hint : Continuous fun i : ι ↦ ∫ ω', f i (X ω') ∂μ :=
      continuous_integral_of_dominated f X hf hf' hf''
    fun_prop
  exact separableSpaceSup_eq_real hcont

/-! ### 4. Separable Main Theorem and PAC Generalization Corollaries -/

/-- High-probability Rademacher generalization bound for separable, first-countable parameter
spaces `ι` with coordinatewise continuous `f`:
`ℙ(2 ℜₙ + ε ≤ UDₙ) ≤ exp(-ε² n / (2 b²))` for all `ε ≥ 0`. -/
theorem uniform_deviation_tail_bound_separable_of_pos
    {ι α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [Nonempty ι]
    [TopologicalSpace ι] [SeparableSpace ι] [FirstCountableTopology ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i))
    (X : Ω → α) (hX : Measurable X)
    {b : ℝ} (hb : 0 < b) (hf' : ∀ i x, |f i x| ≤ b)
    (hf'' : ∀ x : α, Continuous fun i ↦ f i x)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((Measure.pi fun _ : Fin n ↦ μ)
      {ω | 2 * rademacherComplexity n f μ X + ε ≤
        uniformDeviation n f μ X (X ∘ ω)}).toReal ≤
      Real.exp (- ε ^ 2 * (n : ℝ) / (2 * b ^ 2)) := by
  have hrad := rademacherComplexity_eq_denseSeq n f μ X hf''
  have hud : ∀ ω : Fin n → Ω,
      uniformDeviation n f μ X (X ∘ ω) =
        uniformDeviation n (f ∘ TopologicalSpace.denseSeq ι) μ X (X ∘ ω) := fun ω ↦
    uniformDeviation_eq_denseSeq n f X (fun i ↦ (hf i).comp hX) hf' hf'' (X ∘ ω)
  have hset :
      {ω : Fin n → Ω | 2 * rademacherComplexity n f μ X + ε ≤ uniformDeviation n f μ X (X ∘ ω)} =
        {ω : Fin n → Ω |
          2 * rademacherComplexity n (f ∘ TopologicalSpace.denseSeq ι) μ X + ε ≤
            uniformDeviation n (f ∘ TopologicalSpace.denseSeq ι) μ X (X ∘ ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hrad, hud ω]
  rw [hset]
  exact uniform_deviation_tail_bound_countable_of_pos
    (f ∘ TopologicalSpace.denseSeq ι) (fun k ↦ hf _) X hX hb (fun k x ↦ hf' _ x) hε

/-- Companion PAC `δ`-form generalization bound for countable function families: with probability
at least `1 - δ` over the `n`-fold product measure, `uniformDeviation n f μ X (X ∘ ω)` is at most
`2 * rademacherComplexity n f μ X + b * √(2 * Real.log (1 / δ) / n)`. -/
theorem uniform_deviation_pac_bound_countable
    {ι α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i))
    (X : Ω → α) (hX : Measurable X)
    {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ i x, |f i x| ≤ b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μ)
      {ω | uniformDeviation n f μ X (X ∘ ω) ≤
        2 * rademacherComplexity n f μ X +
          b * √(2 * Real.log (1 / δ) / (n : ℝ))}).toReal := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hf0 : ∀ i x, f i x = 0 := fun i x ↦ abs_nonpos_iff.mp (hf' i x)
    have hud0 : ∀ ω : Fin n → Ω, uniformDeviation n f μ X (X ∘ ω) = 0 := fun ω ↦ by
      simp [uniformDeviation_def, hf0]
    have hrad0 : rademacherComplexity n f μ X = 0 := by
      simp [rademacherComplexity_def, empiricalRademacherComplexity_def, hf0]
    have huniv :
        {ω : Fin n → Ω | uniformDeviation n f μ X (X ∘ ω) ≤
          2 * rademacherComplexity n f μ X +
            0 * √(2 * Real.log (1 / δ) / (n : ℝ))} = Set.univ := by
      ext ω
      simp [hud0 ω, hrad0]
    rw [huniv, measure_univ, ENNReal.toReal_one]
    linarith
  · let ε : ℝ := b * √(2 * Real.log (1 / δ) / (n : ℝ))
    have hlog_nonneg : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    have hε_nonneg : 0 ≤ ε := mul_nonneg hb_pos.le (Real.sqrt_nonneg _)
    have hexp : Real.exp (- ε ^ 2 * (n : ℝ) / (2 * b ^ 2)) = δ := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hb_ne : b ≠ 0 := hb_pos.ne'
      have harg : - ε ^ 2 * (n : ℝ) / (2 * b ^ 2) = -Real.log (1 / δ) := by
        dsimp [ε]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog_nonneg) (by positivity))]
        field_simp
      rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ)]
      field_simp
    let A : Set (Fin n → Ω) :=
      {ω | uniformDeviation n f μ X (X ∘ ω) ≤ 2 * rademacherComplexity n f μ X + ε}
    have hA_meas : MeasurableSet A :=
      measurableSet_le (measurable_uniformDeviation_comp f hf X hX) measurable_const
    have hcompl_sub :
        Aᶜ ⊆ {ω | 2 * rademacherComplexity n f μ X + ε ≤ uniformDeviation n f μ X (X ∘ ω)} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A] at hω ⊢
      exact hω.le
    have htail : ((Measure.pi fun _ : Fin n ↦ μ) Aᶜ).toReal ≤ δ :=
      ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcompl_sub)).trans
        (uniform_deviation_tail_bound_countable_of_pos f hf X hX hb_pos hf' hε_nonneg)).trans_eq
        hexp
    have hsum :
        ((Measure.pi fun _ : Fin n ↦ μ) A).toReal +
          ((Measure.pi fun _ : Fin n ↦ μ) Aᶜ).toReal = 1 :=
      probReal_add_probReal_compl hA_meas
    linarith

/-- Companion PAC `δ`-form generalization bound for separable, first-countable parameter spaces
when `i ↦ f i x` is continuous for every `x : α`. -/
theorem uniform_deviation_pac_bound_separable
    {ι α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [Nonempty ι]
    [TopologicalSpace ι] [SeparableSpace ι] [FirstCountableTopology ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i))
    (X : Ω → α) (hX : Measurable X)
    {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ i x, |f i x| ≤ b)
    (hf'' : ∀ x : α, Continuous fun i ↦ f i x)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μ)
      {ω | uniformDeviation n f μ X (X ∘ ω) ≤
        2 * rademacherComplexity n f μ X +
          b * √(2 * Real.log (1 / δ) / (n : ℝ))}).toReal := by
  have hrad := rademacherComplexity_eq_denseSeq n f μ X hf''
  have hud : ∀ ω : Fin n → Ω,
      uniformDeviation n f μ X (X ∘ ω) =
        uniformDeviation n (f ∘ TopologicalSpace.denseSeq ι) μ X (X ∘ ω) := fun ω ↦
    uniformDeviation_eq_denseSeq n f X (fun i ↦ (hf i).comp hX) hf' hf'' (X ∘ ω)
  have hset :
      {ω : Fin n → Ω | uniformDeviation n f μ X (X ∘ ω) ≤
        2 * rademacherComplexity n f μ X +
          b * √(2 * Real.log (1 / δ) / (n : ℝ))} =
        {ω : Fin n → Ω | uniformDeviation n (f ∘ TopologicalSpace.denseSeq ι) μ X (X ∘ ω) ≤
          2 * rademacherComplexity n (f ∘ TopologicalSpace.denseSeq ι) μ X +
            b * √(2 * Real.log (1 / δ) / (n : ℝ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hrad, hud ω]
  rw [hset]
  exact uniform_deviation_pac_bound_countable hn
    (f ∘ TopologicalSpace.denseSeq ι) (fun k ↦ hf _) X hX hb (fun k x ↦ hf' _ x) hδ hδ1

end Papers.arxiv_2503_19605
