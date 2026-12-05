module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Finite-Dimensional Uniform Projective Measure Family

Defines the finite-dimensional uniform measures `uniformFinsetMeasure` on `J → S` (`J : Finset ℤ`)
and proves `isProbabilityMeasure_uniformFinsetMeasure` and
`isProjectiveMeasureFamily_uniformFinsetMeasure` supporting
`Papers.arxiv_2507_06896.ExpansivityMeasure`.
-/

public section

namespace Papers.arxiv_2507_06896

open MeasureTheory
open scoped ENNReal

/-- Finite-dimensional uniform probability measure on `J → S` assigning weight `|S|⁻¹ ^ |J|` to
each singleton pattern. -/
noncomputable def uniformFinsetMeasure (S : Type*) [Fintype S]
    [MeasurableSpace S] (J : Finset ℤ) : Measure (∀ _ : J, S) :=
  (Fintype.card S : ℝ≥0∞)⁻¹ ^ J.card • Measure.count

/-- Singleton mass under `uniformFinsetMeasure`. -/
theorem uniformFinsetMeasure_apply_singleton {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (J : Finset ℤ) (p : J → S) :
    uniformFinsetMeasure S J {p} = (Fintype.card S : ℝ≥0∞)⁻¹ ^ J.card := by
  rw [uniformFinsetMeasure, smul_apply, smul_eq_mul, Measure.count_singleton p, mul_one]

/-- Every finite-dimensional uniform measure `uniformFinsetMeasure S J` is a probability measure
when `S` is nonempty. -/
theorem isProbabilityMeasure_uniformFinsetMeasure {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (J : Finset ℤ) :
    IsProbabilityMeasure (uniformFinsetMeasure S J) := by
  refine ⟨?_⟩
  have huniv : Measure.count (Set.univ : Set (J → S)) = (Fintype.card S : ℝ≥0∞) ^ J.card := by
    rw [Measure.count_apply_finite _ Set.finite_univ, Set.Finite.toFinset_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]
  rw [uniformFinsetMeasure, smul_apply, smul_eq_mul, huniv]
  have hs0 : (Fintype.card S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hstop : (Fintype.card S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← mul_pow, ENNReal.inv_mul_cancel hs0 hstop, one_pow]

/-- The family `uniformFinsetMeasure S` is projective under restriction `Finset.restrict₂`. -/
theorem isProjectiveMeasureFamily_uniformFinsetMeasure (S : Type*) [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] :
    IsProjectiveMeasureFamily (α := fun _ : ℤ ↦ S) (uniformFinsetMeasure S) := by
  classical
  intro I J hJI
  rw [Measure.ext_iff_singleton]
  intro p
  have hmeas_res : Measurable (Finset.restrict₂ (π := fun _ : ℤ ↦ S) hJI) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨j.1, hJI j.2⟩ : I)
  rw [Measure.map_apply hmeas_res (measurableSet_singleton p),
    uniformFinsetMeasure_apply_singleton, uniformFinsetMeasure, smul_apply, smul_eq_mul]
  let fiberEquiv :
      {q : I → S // Finset.restrict₂ (π := fun _ : ℤ ↦ S) hJI q = p} ≃
        ((I \ J : Finset ℤ) → S) :=
    { toFun := fun q y ↦ q.1 ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
      invFun := fun r ↦
        ⟨fun x ↦ if hx : x.1 ∈ J then p ⟨x.1, hx⟩ else r ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩,
          funext fun j ↦ by simp [Finset.restrict₂, j.2]⟩
      left_inv := fun q ↦ by
        ext x
        by_cases hx : x.1 ∈ J
        · have hq : Finset.restrict₂ (π := fun _ : ℤ ↦ S) hJI q.1 ⟨x.1, hx⟩ = p ⟨x.1, hx⟩ :=
            congrFun q.2 ⟨x.1, hx⟩
          simpa [Finset.restrict₂, hx] using hq.symm
        · simp [hx]
      right_inv := fun r ↦ by
        ext y
        have hy : y.1 ∉ J := (Finset.mem_sdiff.mp y.2).2
        simp [hy] }
  let Q : Finset (I → S) :=
    Finset.univ.filter (fun q ↦ Finset.restrict₂ (π := fun _ : ℤ ↦ S) hJI q = p)
  have hpre_eq : Finset.restrict₂ (π := fun _ : ℤ ↦ S) hJI ⁻¹' {p} = (Q : Set (I → S)) := by
    ext q
    simp [Q]
  have hcard_fiber :
      Measure.count (Finset.restrict₂ (π := fun _ : ℤ ↦ S) hJI ⁻¹' {p}) =
        (Fintype.card S : ℝ≥0∞) ^ (I \ J).card := by
    rw [hpre_eq, Measure.count_apply_finset]
    have hcard_nat : Q.card = Fintype.card S ^ (I \ J).card := by
      have h1 : Q.card =
          Fintype.card {q : I → S // Finset.restrict₂ (π := fun _ : ℤ ↦ S) hJI q = p} :=
        (Fintype.card_subtype _).symm
      rw [h1, Fintype.card_congr fiberEquiv, Fintype.card_fun, Fintype.card_coe]
    rw [hcard_nat, Nat.cast_pow]
  have hcard_split : I.card = (I \ J).card + J.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset hJI]
  have hs0 : (Fintype.card S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hstop : (Fintype.card S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcard_fiber, hcard_split, pow_add]
  refine Eq.symm ?_
  calc (Fintype.card S : ℝ≥0∞)⁻¹ ^ (I \ J).card * (Fintype.card S : ℝ≥0∞)⁻¹ ^ J.card *
        (Fintype.card S : ℝ≥0∞) ^ (I \ J).card
      = (Fintype.card S : ℝ≥0∞)⁻¹ ^ J.card *
          (((Fintype.card S : ℝ≥0∞)⁻¹ * (Fintype.card S : ℝ≥0∞)) ^ (I \ J).card) := by
        rw [mul_pow]; ring
    _ = (Fintype.card S : ℝ≥0∞)⁻¹ ^ J.card := by
        rw [ENNReal.inv_mul_cancel hs0 hstop, one_pow, mul_one]

end Papers.arxiv_2507_06896
