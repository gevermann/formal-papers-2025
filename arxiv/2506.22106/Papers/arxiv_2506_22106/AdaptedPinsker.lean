module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Beiglböck, Markus Zona, "Pinsker's
   inequality for adapted total variation", arXiv:2506.22106, https://arxiv.org/abs/2506.22106.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2506_22106.IteratedATV
public import Papers.arxiv_2506_22106.Tightness

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Adapted Pinsker's Inequality and Tightness

This module establishes the main theorem of Beiglböck and Zona (arXiv:2506.22106): the
adapted Pinsker inequality `aTV μ ν ≤ √n √(2 H(μ | ν))` for probability measures on finite
products of standard Borel (in particular, Polish) spaces, together with exact product-space
formulas proving tightness of the constant `√n` for every `n ≥ 1`, and concrete separation
witnesses on `Fin 2 → Bool`.

## Main declarations

* `Papers.arxiv_2506_22106.klDiv_prefixLaw_eq_sum_lintegral`,
  `Papers.arxiv_2506_22106.klDiv_eq_sum_lintegral_condMarginal`,
  `Papers.arxiv_2506_22106.sum_lintegral_iteratedMeetMeasure_klDiv_le`: iterated conditional
  chain rule for Kullback–Leibler divergence and its upper bound on iterated meet-measure
  integrals.
* `Papers.arxiv_2506_22106.sq_aTV_le_two_mul_nat_mul_klDiv`,
  `Papers.arxiv_2506_22106.aTV_le_rpow_half_two_mul_nat_mul_klDiv`,
  `Papers.arxiv_2506_22106.toReal_aTV_le_sqrt_mul_sqrt_klDiv`,
  `Papers.arxiv_2506_22106.aTV_le_of_polishSpace`,
  `Papers.arxiv_2506_22106.toReal_aTV_le_of_polishSpace`: the **adapted Pinsker inequality** in
  both extended (`ℝ≥0∞`, unconditional) and real-valued (`ℝ`, guarded by `klDiv μ ν ≠ ⊤`) forms.
* `Papers.arxiv_2506_22106.aTV_pi_succ`,
  `Papers.arxiv_2506_22106.aTV_pi_of_const_etvDist`,
  `Papers.arxiv_2506_22106.aTV_tightProductMeasure`,
  `Papers.arxiv_2506_22106.tendsto_aTV_tightProduct_ratio`,
  `Papers.arxiv_2506_22106.tendsto_aTV_div_sqrt_tightProduct`,
  `Papers.arxiv_2506_22106.aTV_pi_tightHalfEventMeasure`,
  `Papers.arxiv_2506_22106.tendsto_aTV_tightHalfEvent_ratio`,
  `Papers.arxiv_2506_22106.tendsto_aTV_div_sqrt_tightHalfEvent`: exact product-measure
  recursions and asymptotic tightness for every `n ≥ 1`, both on `Fin n → Bool` and on general
  standard Borel product spaces admitting half-measure events.
* `Papers.arxiv_2506_22106.exists_finTwo_strict_etvDist_lt_aTV`,
  `Papers.arxiv_2506_22106.exists_finTwo_dependent_separation`,
  `Papers.arxiv_2506_22106.aTV_eq_etvDist_finOne_tightBernoulli`: non-vacuity and separation
  witnesses (`n = 2` product and non-product dependent laws, and `n = 1` equality).

## Source correspondence

From `Main.tex` (arXiv:2506.22106):
* Section 1: `sq_aTV_le_two_mul_nat_mul_klDiv`,
  `aTV_le_rpow_half_two_mul_nat_mul_klDiv`, `toReal_aTV_le_sqrt_mul_sqrt_klDiv`,
  `aTV_le_of_polishSpace`, `toReal_aTV_le_of_polishSpace`.
* Section 1 & Section 2: `aTV_tightProductMeasure`,
  `tendsto_aTV_tightProduct_ratio`, `tendsto_aTV_div_sqrt_tightProduct`,
  `aTV_pi_tightHalfEventMeasure`, `tendsto_aTV_tightHalfEvent_ratio`,
  `tendsto_aTV_div_sqrt_tightHalfEvent`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory InformationTheory Set Filter Topology TauCeti ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2506_22106

/-! ### 1. Conditional Relative-Entropy Chain Rule -/

section KLChainRule

private lemma eq_dirac_of_subsingleton' {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (a : α) (μ : Measure α) [IsProbabilityMeasure μ] : μ = Measure.dirac a := by
  ext s _
  by_cases ha : a ∈ s
  · have hs : s = univ := eq_univ_iff_forall.2 fun x ↦ (Subsingleton.elim x a) ▸ ha
    rw [hs, measure_univ, measure_univ]
  · have hs : s = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ ha ((Subsingleton.elim a x) ▸ hx)
    rw [hs, measure_empty, measure_empty]

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have hμ : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simpa only [show (⇑e.symm ∘ ⇑e) = id from funext e.left_inv] using Measure.map_id
  have hν : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simpa only [show (⇑e.symm ∘ ⇑e) = id from funext e.left_inv] using Measure.map_id
  calc klDiv μ ν = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [hμ, hν]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

private def prefixFullEquiv' {n : ℕ} (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)] :
    PrefixSpace X n le_rfl ≃ᵐ (∀ i, X i) where
  toFun x i := x i
  invFun x j := x j
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j

private lemma prefixLaw_full_map' {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : Measure (∀ i, X i)) :
    (prefixLaw μ n le_rfl).map (prefixFullEquiv' X) = μ := by
  rw [prefixLaw_def, Measure.map_map (prefixFullEquiv' X).measurable
    (measurable_prefixProj X n le_rfl)]
  exact Measure.map_id

/-- **Prefix chain rule for relative entropy**: for probability measures `μ` and `ν` on a finite
product of standard Borel spaces and any `m ≤ n`, the relative entropy of the prefix laws equals
the sum of expected conditional relative entropies over steps `< m`. -/
theorem klDiv_prefixLaw_eq_sum_lintegral {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ (m : ℕ) (hm : m ≤ n),
      klDiv (prefixLaw μ m hm) (prefixLaw ν m hm) =
        ∑ k : Fin m, ∫⁻ x, klDiv (condMarginal μ ⟨k.1, lt_of_lt_of_le k.isLt hm⟩ x)
            (condMarginal ν ⟨k.1, lt_of_lt_of_le k.isLt hm⟩ x)
          ∂(prefixLaw μ k.1 (le_of_lt (lt_of_lt_of_le k.isLt hm)))
  | 0, hm => by
    let _ : Subsingleton (PrefixSpace X 0 hm) := ⟨fun x y ↦ funext fun j ↦ j.elim0⟩
    rw [eq_dirac_of_subsingleton' isEmptyElim (prefixLaw μ 0 hm),
      eq_dirac_of_subsingleton' isEmptyElim (prefixLaw ν 0 hm),
      klDiv_self, Finset.univ_eq_empty, Finset.sum_empty]
  | m + 1, hm => by
    have hm_le : m ≤ n := Nat.le_of_succ_le hm
    let _ : IsMarkovKernel (condMarginal μ ⟨m, hm⟩) := instIsMarkovKernelCondMarginal μ ⟨m, hm⟩
    let _ : IsMarkovKernel (condMarginal ν ⟨m, hm⟩) := instIsMarkovKernelCondMarginal ν ⟨m, hm⟩
    rw [prefixLaw_succ_eq_compProd μ m hm, prefixLaw_succ_eq_compProd ν m hm,
      klDiv_map_measurableEquiv (prefixSnocEquiv X m hm).symm,
      TauCeti.klDiv_compProd_eq_add_lintegral,
      klDiv_prefixLaw_eq_sum_lintegral μ ν m hm_le, Fin.sum_univ_castSucc]
    rfl

/-- **Iterated conditional chain rule for relative entropy**: for probability measures `μ` and `ν`
on `∀ i : Fin n, X i`, `klDiv μ ν` equals the sum over `k : Fin n` of the expected conditional
relative entropies `∫⁻ x, klDiv (condMarginal μ k x) (condMarginal ν k x) ∂(prefixLaw μ k)`. -/
theorem klDiv_eq_sum_lintegral_condMarginal {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν = ∑ k : Fin n, ∫⁻ x, klDiv (condMarginal μ k x) (condMarginal ν k x)
      ∂(prefixLaw μ k.1 (le_of_lt k.isLt)) := by
  have h1 : klDiv μ ν = klDiv (prefixLaw μ n le_rfl) (prefixLaw ν n le_rfl) := by
    convert klDiv_map_measurableEquiv (prefixFullEquiv' X) (prefixLaw μ n le_rfl)
      (prefixLaw ν n le_rfl) <;> exact (prefixLaw_full_map' _).symm
  rw [h1]
  simpa using klDiv_prefixLaw_eq_sum_lintegral μ ν n le_rfl

/-- **Meet-measure dominance for conditional relative entropy**: replacing each prefix law
`prefixLaw μ k` by the dominated `iteratedMeetMeasure μ ν k` bounds the summed conditional
relative entropy from above by `klDiv μ ν`. -/
theorem sum_lintegral_iteratedMeetMeasure_klDiv_le {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∑ k : Fin n, ∫⁻ x, klDiv (condMarginal μ k x) (condMarginal ν k x)
        ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)) ≤ klDiv μ ν := by
  rw [klDiv_eq_sum_lintegral_condMarginal μ ν]
  exact Finset.sum_le_sum fun k _ ↦
    lintegral_mono' (iteratedMeetMeasure_le_prefixLaw_left μ ν k.1 (le_of_lt k.isLt)) le_rfl

end KLChainRule

/-! ### 2. Adapted Pinsker's Inequality -/

section AdaptedPinskerInequality

private lemma lintegral_sq_le_lintegral_sq_of_univ_le_one {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) (hρ : ρ univ ≤ 1) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂ρ) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂ρ := by
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ Real.HolderConjugate.two_two
    hf.aemeasurable aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, one_mul,
    one_div] at hH
  have hrhs_le : (∫⁻ x, f x ^ 2 ∂ρ) ^ (2 : ℝ)⁻¹ * (ρ univ) ^ (2 : ℝ)⁻¹ ≤
      (∫⁻ x, f x ^ 2 ∂ρ) ^ (2 : ℝ)⁻¹ := by
    calc (∫⁻ x, f x ^ 2 ∂ρ) ^ (2 : ℝ)⁻¹ * (ρ univ) ^ (2 : ℝ)⁻¹
        ≤ (∫⁻ x, f x ^ 2 ∂ρ) ^ (2 : ℝ)⁻¹ * (1 : ℝ≥0∞) ^ (2 : ℝ)⁻¹ :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hρ (by norm_num)) _
      _ = (∫⁻ x, f x ^ 2 ∂ρ) ^ (2 : ℝ)⁻¹ := by simp
  have hsq := pow_le_pow_left' (hH.trans hrhs_le) 2
  simpa only [← ENNReal.rpow_two ((∫⁻ x, f x ^ 2 ∂ρ) ^ (2 : ℝ)⁻¹),
    ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)] using hsq

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, a i ^ 2 := by
  by_cases htop : ∃ i ∈ s, a i = ⊤
  · obtain ⟨i₀, hi₀, ha₀⟩ := htop
    have hcard_ne : (s.card : ℝ≥0∞) ≠ 0 := by
      have hne : s.Nonempty := ⟨i₀, hi₀⟩
      exact Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hsum_top : ∑ i ∈ s, a i ^ 2 = ⊤ := by
      rw [eq_top_iff]
      calc ⊤ = a i₀ ^ 2 := by simp [ha₀]
        _ ≤ ∑ i ∈ s, a i ^ 2 :=
          Finset.single_le_sum (f := fun i ↦ a i ^ 2) (fun _ _ ↦ zero_le) hi₀
    rw [hsum_top, ENNReal.mul_top hcard_ne]
    exact le_top
  · push Not at htop
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ (a i).toReal) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
    have hcs' : (∑ i ∈ s, (a i).toReal) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i).toReal ^ 2 := by
      linarith
    have ho := ENNReal.ofReal_le_ofReal hcs'
    have hnonneg : ∀ i ∈ s, 0 ≤ (a i).toReal := fun _ _ ↦ ENNReal.toReal_nonneg
    have hnonneg_sq : ∀ i ∈ s, 0 ≤ (a i).toReal ^ 2 := fun _ _ ↦ sq_nonneg _
    have htoReal : ∀ i ∈ s, ENNReal.ofReal (a i).toReal = a i :=
      fun i hi ↦ ENNReal.ofReal_toReal (htop i hi)
    calc (∑ i ∈ s, a i) ^ 2
        = (∑ i ∈ s, ENNReal.ofReal (a i).toReal) ^ 2 := by
          rw [Finset.sum_congr rfl fun i hi ↦ (htoReal i hi).symm]
      _ = ENNReal.ofReal ((∑ i ∈ s, (a i).toReal) ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg hnonneg,
            ← ENNReal.ofReal_pow (Finset.sum_nonneg hnonneg)]
      _ ≤ ENNReal.ofReal ((s.card : ℝ) * ∑ i ∈ s, (a i).toReal ^ 2) := ho
      _ = (s.card : ℝ≥0∞) * ∑ i ∈ s, a i ^ 2 := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg s.card), ENNReal.ofReal_natCast,
            ENNReal.ofReal_sum_of_nonneg hnonneg_sq]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [ENNReal.ofReal_pow (hnonneg i hi), htoReal i hi]

/-- **Squared adapted Pinsker's inequality** (`ℝ≥0∞`, unconditional):
for any probability measures `μ` and `ν` on a finite product `∀ i : Fin n, X i` of standard Borel
spaces, `(aTV μ ν) ^ 2 ≤ 2 * n * klDiv μ ν`. -/
theorem sq_aTV_le_two_mul_nat_mul_klDiv {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    aTV μ ν ^ 2 ≤ 2 * (n : ℝ≥0∞) * klDiv μ ν := by
  have hm_etv : ∀ k : Fin n,
      Measurable fun x ↦ etvDist (condMarginal μ k x) (condMarginal ν k x) := fun k ↦
    let _ := instIsFiniteKernelCondMarginal μ k
    let _ := instIsFiniteKernelCondMarginal ν k
    measurable_etvDist_kernels_diag (condMarginal μ k) (condMarginal ν k)
  have hm_kl : ∀ k : Fin n,
      Measurable fun x ↦ klDiv (condMarginal μ k x) (condMarginal ν k x) := fun k ↦
    let _ := instIsFiniteKernelCondMarginal μ k
    let _ := instIsFiniteKernelCondMarginal ν k
    ProbabilityTheory.Kernel.measurable_klDiv (condMarginal μ k) (condMarginal ν k)
  calc aTV μ ν ^ 2
      = (∑ k : Fin n, ∫⁻ x, etvDist (condMarginal μ k x) (condMarginal ν k x)
          ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt))) ^ 2 := by
            rw [aTV_eq_sum_lintegral_etvDist]
    _ ≤ (n : ℝ≥0∞) * ∑ k : Fin n,
          (∫⁻ x, etvDist (condMarginal μ k x) (condMarginal ν k x)
            ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt))) ^ 2 := by
            simpa only [Finset.card_fin] using
              sq_sum_le_card_mul_sum_sq Finset.univ fun k : Fin n ↦
                ∫⁻ x, etvDist (condMarginal μ k x) (condMarginal ν k x)
                  ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt))
    _ ≤ (n : ℝ≥0∞) * ∑ k : Fin n,
          ∫⁻ x, etvDist (condMarginal μ k x) (condMarginal ν k x) ^ 2
            ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ ?_) _
            exact lintegral_sq_le_lintegral_sq_of_univ_le_one
              (iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt))
              (iteratedMeetMeasure_univ_le_one μ ν k.1 _) (hm_etv k)
    _ ≤ (n : ℝ≥0∞) * ∑ k : Fin n,
          ∫⁻ x, 2 * klDiv (condMarginal μ k x) (condMarginal ν k x)
            ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ lintegral_mono fun x ↦ ?_) _
            let _ := instIsMarkovKernelCondMarginal μ k
            let _ := instIsMarkovKernelCondMarginal ν k
            exact TauCeti.etvDist_sq_le_two_mul_klDiv
    _ = 2 * (n : ℝ≥0∞) * ∑ k : Fin n,
          ∫⁻ x, klDiv (condMarginal μ k x) (condMarginal ν k x)
            ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)) := by
            have hconst (k : Fin n) :
                ∫⁻ x, 2 * klDiv (condMarginal μ k x) (condMarginal ν k x)
                    ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)) =
                  2 * ∫⁻ x, klDiv (condMarginal μ k x) (condMarginal ν k x)
                    ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)) :=
              lintegral_const_mul _ (hm_kl k)
            simp_rw [hconst, ← Finset.mul_sum]
            ac_rfl
    _ ≤ 2 * (n : ℝ≥0∞) * klDiv μ ν := by
            exact mul_le_mul_right (sum_lintegral_iteratedMeetMeasure_klDiv_le μ ν) _

/-- **Adapted Pinsker's inequality** (`ℝ≥0∞`, unconditional):
for any probability measures `μ` and `ν` on `∀ i : Fin n, X i` with standard Borel factors,
`aTV μ ν ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (2 * klDiv μ ν) ^ (2⁻¹ : ℝ)`. -/
theorem aTV_le_rpow_half_two_mul_nat_mul_klDiv {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    aTV μ ν ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (2 * klDiv μ ν) ^ (2⁻¹ : ℝ) := by
  have h := sq_aTV_le_two_mul_nat_mul_klDiv μ ν
  rw [show 2 * (n : ℝ≥0∞) * klDiv μ ν = (n : ℝ≥0∞) * (2 * klDiv μ ν) by ac_rfl,
    ← ENNReal.rpow_two (aTV μ ν)] at h
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).2 h

/-- **Adapted Pinsker's inequality** (real-valued, guarded against `klDiv μ ν = ⊤`):
whenever `klDiv μ ν ≠ ⊤`, `(aTV μ ν).toReal ≤ √n * √(2 * (klDiv μ ν).toReal)`. -/
theorem toReal_aTV_le_sqrt_mul_sqrt_klDiv {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) :
    (aTV μ ν).toReal ≤ Real.sqrt n * Real.sqrt (2 * (klDiv μ ν).toReal) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n)) hfin)
    (sq_aTV_le_two_mul_nat_mul_klDiv μ ν)
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast] at h
  have hsqrt := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq ENNReal.toReal_nonneg,
    show (2 : ℝ) * (n : ℝ) * (klDiv μ ν).toReal = (n : ℝ) * (2 * (klDiv μ ν).toReal) by ring,
    Real.sqrt_mul (Nat.cast_nonneg n)] at hsqrt
  exact hsqrt

/-- **Adapted Pinsker's inequality on Polish spaces** (`ℝ≥0∞`, unconditional):
direct Polish-space formulation for probability measures on `∀ i : Fin n, X i`. -/
theorem aTV_le_of_polishSpace {n : ℕ} {X : Fin n → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    aTV μ ν ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (2 * klDiv μ ν) ^ (2⁻¹ : ℝ) :=
  aTV_le_rpow_half_two_mul_nat_mul_klDiv μ ν

/-- **Adapted Pinsker's inequality on Polish spaces** (real-valued, guarded against
`klDiv μ ν = ⊤`). -/
theorem toReal_aTV_le_of_polishSpace {n : ℕ} {X : Fin n → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) :
    (aTV μ ν).toReal ≤ Real.sqrt n * Real.sqrt (2 * (klDiv μ ν).toReal) :=
  toReal_aTV_le_sqrt_mul_sqrt_klDiv μ ν hfin

end AdaptedPinskerInequality

/-! ### 3. Product-Space Recursion and Tightness -/

section ProductTightness

/-- The coordinate-`0` head marginal of a product probability measure `Measure.pi μ₀` is `μ₀ 0`. -/
lemma headMeasure_pi {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (X i)]
    (μ₀ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ₀ i)] :
    headMeasure (Measure.pi μ₀) = μ₀ 0 := by
  rw [headMeasure_eq_map]
  exact (measurePreserving_eval μ₀ 0).map_eq

/-- Under `headTailEquiv X`, a product probability measure `Measure.pi μ₀` maps to
`(μ₀ 0).prod (Measure.pi fun j ↦ μ₀ j.succ)`. -/
lemma pi_map_headTailEquiv {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (X i)]
    (μ₀ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ₀ i)] :
    (Measure.pi μ₀).map (headTailEquiv X) = (μ₀ 0).prod (Measure.pi fun j : Fin n ↦ μ₀ j.succ) := by
  have hpi : Measure.pi μ₀ =
      ((μ₀ 0).prod (Measure.pi fun j : Fin n ↦ μ₀ j.succ)).map (headTailEquiv X).symm := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hpre : (headTailEquiv X).symm ⁻¹' (univ.pi s) =
        s 0 ×ˢ univ.pi (fun j : Fin n ↦ s j.succ) := by
      ext ⟨x₀, t⟩
      simp only [mem_preimage, headTailEquiv_symm_apply, mem_univ_pi, mem_prod]
      exact ⟨fun h ↦ ⟨Fin.cons_zero x₀ t ▸ h 0, fun j ↦ Fin.cons_succ x₀ t j ▸ h j.succ⟩,
        fun ⟨h0, ht⟩ ↦ Fin.cases (by simpa using h0) (fun j ↦ by simpa using ht j)⟩
    rw [Measure.map_apply (headTailEquiv X).symm.measurable
        (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]
  rw [hpi, Measure.map_map (headTailEquiv X).measurable (headTailEquiv X).symm.measurable,
    show (⇑(headTailEquiv X) ∘ ⇑(headTailEquiv X).symm) = id from
      funext (headTailEquiv X).right_inv, Measure.map_id]

/-- Almost surely under `μ₀ 0`, the tail conditional kernel of `Measure.pi μ₀` equals the product
measure on the tail coordinates. -/
lemma tailCondKernel_pi_ae_eq {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (μ₀ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ₀ i)] :
    tailCondKernel (Measure.pi μ₀) =ᵐ[μ₀ 0]
      fun _ ↦ Measure.pi fun j : Fin n ↦ μ₀ j.succ := by
  have hne : ∀ i, Nonempty (X i) := fun i ↦ Measure.nonempty_of_neZero (μ₀ i)
  let ρ := (Measure.pi μ₀).map (headTailEquiv X)
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hρ_eq : ρ = (μ₀ 0).prod (Measure.pi fun j : Fin n ↦ μ₀ j.succ) := pi_map_headTailEquiv μ₀
  have hfst : ρ.fst = μ₀ 0 := by rw [hρ_eq, Measure.fst_prod]
  have hcomp : ρ = ρ.fst ⊗ₘ Kernel.const (X 0) (Measure.pi fun j : Fin n ↦ μ₀ j.succ) := by
    rw [hfst, Measure.compProd_const, hρ_eq]
  have hae := eq_condKernel_of_measure_eq_compProd
    (Kernel.const (X 0) (Measure.pi fun j : Fin n ↦ μ₀ j.succ)) hcomp
  rw [hfst] at hae
  filter_upwards [hae] with x₀ hx₀
  rw [tailCondKernel_eq_condKernel]
  exact hx₀.symm

/-- **One-step product-measure recursion for `aTV`**:
`aTV (Measure.pi μ₀) (Measure.pi ν₀) = etvDist (μ₀ 0) (ν₀ 0) + (μ₀ 0 ⊓ ν₀ 0) univ * aTV (tail)`.
-/
theorem aTV_pi_succ {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (μ₀ ν₀ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ₀ i)] [∀ i, IsProbabilityMeasure (ν₀ i)] :
    aTV (Measure.pi μ₀) (Measure.pi ν₀) =
      etvDist (μ₀ 0) (ν₀ 0) +
        (μ₀ 0 ⊓ ν₀ 0) univ *
          aTV (Measure.pi fun j : Fin n ↦ μ₀ j.succ) (Measure.pi fun j : Fin n ↦ ν₀ j.succ) := by
  rw [aTV_eq_etvDist_add_lintegral, headMeasure_pi, headMeasure_pi]
  congr 1
  have h1 := (tailCondKernel_pi_ae_eq μ₀).filter_mono
    (Measure.absolutelyContinuous_of_le
      (inf_le_left : μ₀ 0 ⊓ ν₀ 0 ≤ μ₀ 0)).ae_le
  have h2 := (tailCondKernel_pi_ae_eq ν₀).filter_mono
    (Measure.absolutelyContinuous_of_le
      (inf_le_right : μ₀ 0 ⊓ ν₀ 0 ≤ ν₀ 0)).ae_le
  calc ∫⁻ x₀, aTV (tailCondKernel (Measure.pi μ₀) x₀) (tailCondKernel (Measure.pi ν₀) x₀)
        ∂(μ₀ 0 ⊓ ν₀ 0)
      = ∫⁻ _, aTV (Measure.pi fun j : Fin n ↦ μ₀ j.succ)
          (Measure.pi fun j : Fin n ↦ ν₀ j.succ) ∂(μ₀ 0 ⊓ ν₀ 0) := by
            refine lintegral_congr_ae ?_
            filter_upwards [h1, h2] with x₀ hx1 hx2
            rw [hx1, hx2]
    _ = (μ₀ 0 ⊓ ν₀ 0) univ *
          aTV (Measure.pi fun j : Fin n ↦ μ₀ j.succ) (Measure.pi fun j : Fin n ↦ ν₀ j.succ) := by
            rw [lintegral_const, mul_comm]

/-- **Closed form of `aTV` for product measures with uniform marginal TV and meet mass**. -/
theorem aTV_pi_of_const_etvDist :
    ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
      (μ₀ ν₀ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ₀ i)]
      [∀ i, IsProbabilityMeasure (ν₀ i)] {d r : ℝ≥0∞},
      (∀ i, etvDist (μ₀ i) (ν₀ i) = d) → (∀ i, (μ₀ i ⊓ ν₀ i) univ = r) →
      aTV (Measure.pi μ₀) (Measure.pi ν₀) = ∑ k : Fin n, d * r ^ (k : ℕ)
  | 0, _, _, _, μ₀, ν₀, _, _, _, _, _, _ => by
    rw [aTV_n0, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, _, _, _, μ₀, ν₀, _, _, d, r, hd, hr => by
    rw [aTV_pi_succ μ₀ ν₀, hd 0, hr 0,
      aTV_pi_of_const_etvDist (fun j ↦ μ₀ j.succ) (fun j ↦ ν₀ j.succ)
        (fun j ↦ hd j.succ) (fun j ↦ hr j.succ),
      Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']
      ac_rfl

/-- **Exact `aTV` formula for the binary product witness** on `Fin n → Bool`:
for `ε ∈ [0, 1 / 2]`, `aTV (tightProductMeasure n (tightBernoulli ε))`
`(tightProductMeasure n tightBernoulliRef) = ENNReal.ofReal (2 - 2 * (1 - ε)^n)`. -/
theorem aTV_tightProductMeasure (n : ℕ) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    aTV (tightProductMeasure n (tightBernoulli ε)) (tightProductMeasure n tightBernoulliRef) =
      ENNReal.ofReal (2 - 2 * (1 - ε) ^ n) := by
  have _ : IsProbabilityMeasure (tightBernoulli ε) :=
    isProbabilityMeasure_tightBernoulli_of_mem_Icc hε
  rw [tightProductMeasure_def, tightProductMeasure_def,
    aTV_pi_of_const_etvDist _ _
      (fun _ ↦ rfl) (fun _ ↦ rfl),
    tightIteratedETVSum_eq n hε]

/-- **Real-valued `aTV` formula for the binary product witness** on `Fin n → Bool` when
`ε ∈ [0, 1 / 2]`. -/
theorem toReal_aTV_tightProductMeasure (n : ℕ) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    (aTV (tightProductMeasure n (tightBernoulli ε))
      (tightProductMeasure n tightBernoulliRef)).toReal = 2 - 2 * (1 - ε) ^ n := by
  have h1 : (1 - ε) ^ n ≤ 1 := pow_le_one₀ (by linarith [hε.2]) (by linarith [hε.1])
  rw [aTV_tightProductMeasure n hε, ENNReal.toReal_ofReal (by linarith)]

/-- **Tightness of the adapted Pinsker constant `√n` on `Fin n → Bool`** (`1 ≤ n`, quadratic ratio
form): `aTV^2 / (n * H(μ | ν)) → 2` as `ε → 0⁺`. -/
theorem tendsto_aTV_tightProduct_ratio {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun ε : ℝ ↦
        (aTV (tightProductMeasure n (tightBernoulli ε))
          (tightProductMeasure n tightBernoulliRef)).toReal ^ 2 /
          ((n : ℝ) *
            (klDiv (tightProductMeasure n (tightBernoulli ε))
              (tightProductMeasure n tightBernoulliRef)).toReal))
      (𝓝[>] 0) (𝓝 2) := by
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  refine (tendsto_tightProduct_ratio_productKL hn).congr' ?_
  filter_upwards [hmem] with ε hε
  rw [toReal_aTV_tightProductMeasure n ⟨hε.1.le, hε.2.le⟩]

/-- **Tightness of the adapted Pinsker constant `√n` on `Fin n → Bool`** (`1 ≤ n`, direct quotient
form): `aTV / (√n * √(2 * H(μ | ν))) → 1` as `ε → 0⁺`. -/
theorem tendsto_aTV_div_sqrt_tightProduct {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun ε : ℝ ↦
        (aTV (tightProductMeasure n (tightBernoulli ε))
          (tightProductMeasure n tightBernoulliRef)).toReal /
          (Real.sqrt n *
            Real.sqrt (2 * (klDiv (tightProductMeasure n (tightBernoulli ε))
              (tightProductMeasure n tightBernoulliRef)).toReal)))
      (𝓝[>] 0) (𝓝 1) := by
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  have hsq : Tendsto
      (fun ε : ℝ ↦
        ((aTV (tightProductMeasure n (tightBernoulli ε))
          (tightProductMeasure n tightBernoulliRef)).toReal /
          (Real.sqrt n *
            Real.sqrt (2 * (klDiv (tightProductMeasure n (tightBernoulli ε))
              (tightProductMeasure n tightBernoulliRef)).toReal))) ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
    have hhalf := (tendsto_aTV_tightProduct_ratio hn).div_const 2
    rw [show (2 : ℝ) / 2 = 1 by norm_num] at hhalf
    refine hhalf.congr' ?_
    filter_upwards [hmem] with ε hε
    have _ : IsProbabilityMeasure (tightBernoulli ε) :=
      isProbabilityMeasure_tightBernoulli_of_mem_Ioo hε
    have hkl : 0 ≤ (klDiv (tightProductMeasure n (tightBernoulli ε))
        (tightProductMeasure n tightBernoulliRef)).toReal := ENNReal.toReal_nonneg
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.sq_sqrt (by positivity), div_div]
    ring
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hmem] with ε _
  exact Real.sqrt_sq (div_nonneg ENNReal.toReal_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)))

/-- **Exact `aTV` formula on general standard Borel product spaces** where each coordinate `ν i`
admits a measurable event `A i` of measure `1 / 2`. -/
theorem aTV_pi_tightHalfEventMeasure {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (A : ∀ i, Set (X i)) (hAm : ∀ i, MeasurableSet (A i)) (hA : ∀ i, ν i (A i) = 2⁻¹)
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    aTV (Measure.pi fun i ↦ tightHalfEventMeasure (ν i) (A i) ε) (Measure.pi ν) =
      ENNReal.ofReal (2 - 2 * (1 - ε) ^ n) := by
  have _ (i : Fin n) : IsProbabilityMeasure (tightHalfEventMeasure (ν i) (A i) ε) :=
    isProbabilityMeasure_tightHalfEventMeasure (ν i) (hAm i) (hA i) (by linarith [hε.1]) hε.2
  rw [aTV_pi_of_const_etvDist _ _
      (fun i ↦ etvDist_tightHalfEventMeasure (ν i) (hAm i) (hA i) hε)
      (fun i ↦ tightHalfEventMeasure_inf_univ (ν i) (hAm i) (hA i) hε),
    ← etvDist_tightBernoulli hε, ← tightBernoulli_inf_tightBernoulliRef_univ hε,
    tightIteratedETVSum_eq n hε]

/-- **Real-valued `aTV` formula on general standard Borel product spaces** with half-measure
coordinate events for `ε ∈ [0, 1 / 2]`. -/
theorem toReal_aTV_pi_tightHalfEventMeasure {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (A : ∀ i, Set (X i)) (hAm : ∀ i, MeasurableSet (A i)) (hA : ∀ i, ν i (A i) = 2⁻¹)
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    (aTV (Measure.pi fun i ↦ tightHalfEventMeasure (ν i) (A i) ε) (Measure.pi ν)).toReal =
      2 - 2 * (1 - ε) ^ n := by
  have h1 : (1 - ε) ^ n ≤ 1 := pow_le_one₀ (by linarith [hε.2]) (by linarith [hε.1])
  rw [aTV_pi_tightHalfEventMeasure ν A hAm hA hε, ENNReal.toReal_ofReal (by linarith)]

/-- **Tightness of the adapted Pinsker constant `√n` on general standard Borel product spaces**
(`1 ≤ n`, quadratic ratio form) whenever each factor admits a measurable set of measure `1 / 2`. -/
theorem tendsto_aTV_tightHalfEvent_ratio {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (A : ∀ i, Set (X i)) (hAm : ∀ i, MeasurableSet (A i)) (hA : ∀ i, ν i (A i) = 2⁻¹) :
    Tendsto
      (fun ε : ℝ ↦
        (aTV (Measure.pi fun i ↦ tightHalfEventMeasure (ν i) (A i) ε)
          (Measure.pi ν)).toReal ^ 2 /
          ((n : ℝ) *
            (klDiv (Measure.pi fun i ↦ tightHalfEventMeasure (ν i) (A i) ε)
              (Measure.pi ν)).toReal))
      (𝓝[>] 0) (𝓝 2) := by
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  refine (tendsto_tightHalfEvent_ratio hn ν A hAm hA).congr' ?_
  filter_upwards [hmem] with ε hε
  rw [toReal_aTV_pi_tightHalfEventMeasure ν A hAm hA ⟨hε.1.le, hε.2.le⟩]

/-- **Tightness of the adapted Pinsker constant `√n` on general standard Borel product spaces**
(`1 ≤ n`, direct quotient form) whenever each factor admits a measurable set of measure `1 / 2`.
-/
theorem tendsto_aTV_div_sqrt_tightHalfEvent {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (A : ∀ i, Set (X i)) (hAm : ∀ i, MeasurableSet (A i)) (hA : ∀ i, ν i (A i) = 2⁻¹) :
    Tendsto
      (fun ε : ℝ ↦
        (aTV (Measure.pi fun i ↦ tightHalfEventMeasure (ν i) (A i) ε)
          (Measure.pi ν)).toReal /
          (Real.sqrt n *
            Real.sqrt (2 * (klDiv (Measure.pi fun i ↦ tightHalfEventMeasure (ν i) (A i) ε)
              (Measure.pi ν)).toReal)))
      (𝓝[>] 0) (𝓝 1) := by
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  have hsq : Tendsto
      (fun ε : ℝ ↦
        ((aTV (Measure.pi fun i ↦ tightHalfEventMeasure (ν i) (A i) ε)
          (Measure.pi ν)).toReal /
          (Real.sqrt n *
            Real.sqrt (2 * (klDiv (Measure.pi fun i ↦ tightHalfEventMeasure (ν i) (A i) ε)
              (Measure.pi ν)).toReal))) ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
    have hhalf := (tendsto_aTV_tightHalfEvent_ratio hn ν A hAm hA).div_const 2
    rw [show (2 : ℝ) / 2 = 1 by norm_num] at hhalf
    refine hhalf.congr' ?_
    filter_upwards [hmem] with ε hε
    have _ (i : Fin n) : IsProbabilityMeasure (tightHalfEventMeasure (ν i) (A i) ε) :=
      isProbabilityMeasure_tightHalfEventMeasure (ν i) (hAm i) (hA i) (by linarith [hε.1]) hε.2.le
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.sq_sqrt (by positivity), div_div]
    ring
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hmem] with ε _
  exact Real.sqrt_sq (div_nonneg ENNReal.toReal_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)))

end ProductTightness

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma finTwo_bool_sum (f : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, f x) =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  have hcard : ∀ x : Fin 2 → Bool,
      x = ![false, false] ∨ x = ![false, true] ∨ x = ![true, false] ∨ x = ![true, true] := by
    intro x
    cases h0 : x 0 <;> cases h1 : x 1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  have heq : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext x; simp [hcard x]
  have hne01 : (![false, false] : Fin 2 → Bool) ∉
      ({![false, true], ![true, false], ![true, true]} : Finset (Fin 2 → Bool)) := by
    simp [funext_iff, Fin.forall_fin_two]
  have hne12 : (![false, true] : Fin 2 → Bool) ∉
      ({![true, false], ![true, true]} : Finset (Fin 2 → Bool)) := by
    simp [funext_iff, Fin.forall_fin_two]
  have hne23 : (![true, false] : Fin 2 → Bool) ≠ ![true, true] := by
    simp [funext_iff, Fin.forall_fin_two]
  rw [heq, Finset.sum_insert hne01, Finset.sum_insert hne12,
    Finset.sum_pair hne23]
  ring

private lemma tightBernoulliRef_pi2_singleton (x : Fin 2 → Bool) :
    tightProductMeasure 2 tightBernoulliRef {x} = (4⁻¹ : ℝ≥0∞) := by
  rw [tightProductMeasure_def, Measure.pi_singleton, Fin.prod_univ_two,
    tightBernoulliRef_singleton, tightBernoulliRef_singleton,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma tightBernoulliRef_pi2_real_singleton (x : Fin 2 → Bool) :
    (tightProductMeasure 2 tightBernoulliRef).real {x} = 1 / 4 := by
  rw [measureReal_def, tightBernoulliRef_pi2_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- **Strict separation witness on `Fin 2 → Bool` (product laws)**: for `ε = 1 / 4`, the product
measures `μ = (tightBernoulli (1 / 4))^{⊗ 2}` and `ν = tightBernoulliRef^{⊗ 2}` satisfy
`etvDist μ ν = 5 / 8 < 7 / 8 = aTV μ ν`, `klDiv μ ν ≠ ⊤`, and a strict adapted Pinsker bound. -/
theorem exists_finTwo_strict_etvDist_lt_aTV :
    ∃ μ ν : Measure (Fin 2 → Bool),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      klDiv μ ν ≠ ⊤ ∧
      etvDist μ ν = ENNReal.ofReal (5 / 8) ∧
      aTV μ ν = ENNReal.ofReal (7 / 8) ∧
      etvDist μ ν < aTV μ ν ∧
      (aTV μ ν).toReal < Real.sqrt 2 * Real.sqrt (2 * (klDiv μ ν).toReal) := by
  let μ := tightProductMeasure 2 (tightBernoulli (1 / 4))
  let ν := tightProductMeasure 2 tightBernoulliRef
  have hprob_ε : IsProbabilityMeasure (tightBernoulli (1 / 4)) :=
    isProbabilityMeasure_tightBernoulli_of_mem_Icc ⟨by norm_num, by norm_num⟩
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  have hprob_ν : IsProbabilityMeasure ν := inferInstance
  have hkl_ne : klDiv μ ν ≠ ⊤ :=
    klDiv_tightProductMeasure_ne_top 2 (klDiv_tightBernoulli_ne_top (by norm_num) (by norm_num))
  have haTV_eq : aTV μ ν = ENNReal.ofReal (7 / 8) := by
    rw [aTV_tightProductMeasure 2 ⟨by norm_num, by norm_num⟩]
    norm_num
  have hμ_sing (x : Fin 2 → Bool) :
      μ.real {x} = (tightBernoulli (1 / 4)).real {x 0} * (tightBernoulli (1 / 4)).real {x 1} := by
    dsimp only [μ]
    rw [measureReal_def, tightProductMeasure_def, Measure.pi_singleton, Fin.prod_univ_two,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have hν_sing (x : Fin 2 → Bool) : ν.real {x} = 1 / 4 :=
    tightBernoulliRef_pi2_real_singleton x
  have htv_real : tvDist μ ν = 5 / 8 := by
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, finTwo_bool_sum]
    simp only [hμ_sing, hν_sing, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one,
      tightBernoulli_real_false (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 4),
      tightBernoulli_real_true (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
    norm_num
  have hetv_eq : etvDist μ ν = ENNReal.ofReal (5 / 8) := by
    rw [← ofReal_tvDist, htv_real]
  have hlt_etv : etvDist μ ν < aTV μ ν := by
    rw [hetv_eq, haTV_eq]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
  have hstrict_pinsker : (aTV μ ν).toReal < Real.sqrt 2 * Real.sqrt (2 * (klDiv μ ν).toReal) := by
    have hlo : 2 * (1 / 4 : ℝ) ^ 2 ≤ (klDiv (tightBernoulli (1 / 4)) tightBernoulliRef).toReal :=
      two_mul_sq_le_toReal_klDiv_tightBernoulli ⟨by norm_num, by norm_num⟩
    have hkl_ge : 1 / 4 ≤ (klDiv μ ν).toReal := by
      dsimp only [μ, ν]
      rw [toReal_klDiv_tightProductMeasure_tightBernoulli (by norm_num) (by norm_num)]
      linarith
    have haTV_real : (aTV μ ν).toReal = 7 / 8 := by
      rw [haTV_eq, ENNReal.toReal_ofReal (by norm_num)]
    have h1_lt : (7 / 8 : ℝ) < 1 := by norm_num
    have h1_le : 1 ≤ Real.sqrt 2 * Real.sqrt (2 * (klDiv μ ν).toReal) := by
      have hsq : (1 : ℝ) ≤ 2 * (2 * (klDiv μ ν).toReal) := by linarith
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_one, Real.sqrt_mul (by norm_num)] at hs
    exact haTV_real ▸ h1_lt.trans_le h1_le
  exact ⟨μ, ν, hprob_μ, hprob_ν, hkl_ne, hetv_eq, haTV_eq, hlt_etv, hstrict_pinsker⟩

/-- **Non-product dependent separation witness on `Fin 2 → Bool`**:
constructs a non-product 2-step Markov distribution `μ` (whose step-1 transition switches between
`tightBernoulli (1 / 6)` and `tightBernoulliRef` depending on coordinate `0`) and compares it
against `ν = tightProductMeasure 2 tightBernoulliRef`, proving `μ` is not a product measure,
`etvDist μ ν = 1 / 2 < 2 / 3 = aTV μ ν`, `klDiv μ ν ≠ ⊤`, and the adapted Pinsker inequality
holds non-vacuously. -/
theorem exists_finTwo_dependent_separation :
    ∃ μ ν : Measure (Fin 2 → Bool),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (μ ≠ Measure.pi fun i ↦ μ.map (Function.eval i)) ∧
      klDiv μ ν ≠ ⊤ ∧
      etvDist μ ν = ENNReal.ofReal (1 / 2) ∧
      aTV μ ν = ENNReal.ofReal (2 / 3) ∧
      etvDist μ ν < aTV μ ν ∧
      (aTV μ ν).toReal ≤ Real.sqrt 2 * Real.sqrt (2 * (klDiv μ ν).toReal) := by
  let X := fun _ : Fin 2 ↦ Bool
  let μ₀ : Measure Bool := tightBernoulli (1 / 4)
  let _ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_tightBernoulli_of_mem_Icc ⟨by norm_num, by norm_num⟩
  let κ_dep : Kernel Bool (∀ j : Fin 1, X j.succ) :=
    Kernel.piecewise (measurableSet_singleton false)
      (Kernel.const Bool (tightProductMeasure 1 (tightBernoulli (1 / 6))))
      (Kernel.const Bool (tightProductMeasure 1 tightBernoulliRef))
  have _ : IsProbabilityMeasure (tightBernoulli (1 / 6)) :=
    isProbabilityMeasure_tightBernoulli_of_mem_Icc ⟨by norm_num, by norm_num⟩
  have _ : IsMarkovKernel κ_dep := Kernel.IsMarkovKernel.piecewise
  let μ : Measure (Fin 2 → Bool) := (μ₀ ⊗ₘ κ_dep).map (headTailEquiv X).symm
  let ν : Measure (Fin 2 → Bool) := tightProductMeasure 2 tightBernoulliRef
  have hprob_μ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hprob_ν : IsProbabilityMeasure ν := inferInstance
  have hμ_map : μ.map (headTailEquiv X) = μ₀ ⊗ₘ κ_dep := by
    dsimp only [μ]
    rw [Measure.map_map (headTailEquiv X).measurable (headTailEquiv X).symm.measurable,
      show (⇑(headTailEquiv X) ∘ ⇑(headTailEquiv X).symm) = id from
        funext (headTailEquiv X).right_inv, Measure.map_id]
  have hμ_head : headMeasure μ = μ₀ := by
    rw [headMeasure_def, hμ_map, Measure.fst_compProd]
  have hμ_tail_ae : tailCondKernel μ =ᵐ[μ₀] κ_dep := by
    let ρ := μ.map (headTailEquiv X)
    let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
    have hρ_fst : ρ.fst = μ₀ := by
      rw [show ρ = μ₀ ⊗ₘ κ_dep from hμ_map, Measure.fst_compProd]
    have hρ_dis : ρ = ρ.fst ⊗ₘ κ_dep := by
      rw [hρ_fst]
      exact hμ_map
    have hae := eq_condKernel_of_measure_eq_compProd κ_dep hρ_dis
    rw [hρ_fst] at hae
    filter_upwards [hae] with x₀ hx₀
    rw [tailCondKernel_eq_condKernel]
    exact hx₀.symm
  have hμ_sing (x : Fin 2 → Bool) :
      μ {x} = μ₀ {x 0} * κ_dep (x 0) {fun j : Fin 1 ↦ x j.succ} := by
    let e := headTailEquiv X
    have hpre : e.symm ⁻¹' ({x} : Set (Fin 2 → Bool)) =
        {(x 0, fun j : Fin 1 ↦ x j.succ)} := by
      ext ⟨b, t⟩
      simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, e, headTailEquiv_symm_apply]
      constructor
      · intro h
        refine ⟨Fin.cons_zero b t ▸ congrArg (fun f ↦ f 0) h, funext fun j ↦ ?_⟩
        exact Fin.cons_succ b t j ▸ congrArg (fun f ↦ f j.succ) h
      · rintro ⟨rfl, rfl⟩
        ext i
        refine Fin.cases (Fin.cons_zero _ _) (fun j ↦ Fin.cons_succ _ _ j) i
    dsimp only [μ]
    rw [Measure.map_apply (headTailEquiv X).symm.measurable (measurableSet_singleton x),
      hpre, ← Set.singleton_prod_singleton,
      Measure.compProd_apply ((measurableSet_singleton _).prod (measurableSet_singleton _))]
    have hset : ∀ b : Bool,
        Prod.mk b ⁻¹' ({x 0} ×ˢ {fun j : Fin 1 ↦ x j.succ}) =
          if b = x 0 then {fun j : Fin 1 ↦ x j.succ} else ∅ := by
      intro b
      by_cases hb : b = x 0
      · subst hb; ext t; simp
      · ext t; simp [hb]
    have hfn : (fun b : Bool ↦ κ_dep b (Prod.mk b ⁻¹' ({x 0} ×ˢ {fun j : Fin 1 ↦ x j.succ}))) =
        ({x 0} : Set Bool).indicator
          (fun _ ↦ κ_dep (x 0) {fun j : Fin 1 ↦ x j.succ}) := by
      ext b
      rw [hset b]
      by_cases hb : b = x 0
      · subst hb; simp
      · simp [hb]
    rw [hfn, lintegral_indicator (measurableSet_singleton (x 0)), setLIntegral_const, mul_comm]
  have hμ_sing_vals (x : Fin 2 → Bool) :
      μ.real {x} =
        if x 0 = false then
          (if x 1 = false then (1 / 2 : ℝ) else 1 / 4)
        else
          (if x 1 = false then (1 / 8 : ℝ) else 1 / 8) := by
    have hk_false : κ_dep false = tightProductMeasure 1 (tightBernoulli (1 / 6)) := by
      simp [κ_dep, Kernel.piecewise_apply]
    have hk_true : κ_dep true = tightProductMeasure 1 tightBernoulliRef := by
      simp [κ_dep, Kernel.piecewise_apply]
    have hμ₀_false : μ₀.real {false} = 3 / 4 := by
      dsimp only [μ₀]
      rw [tightBernoulli_real_false (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 4)]
      norm_num
    have hμ₀_true : μ₀.real {true} = 1 / 4 := by
      dsimp only [μ₀]
      rw [tightBernoulli_real_true (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
      norm_num
    have hpi1_real (ρ : Measure Bool) [IsProbabilityMeasure ρ] (b : Bool) :
        (tightProductMeasure 1 ρ).real {fun _ : Fin 1 ↦ b} = ρ.real {b} := by
      rw [measureReal_def, tightProductMeasure_def, Measure.pi_singleton, Fin.prod_univ_one,
        ← measureReal_def]
    rw [measureReal_def, hμ_sing x, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    cases hx0 : x 0 <;> cases hx1 : x 1
    · have htail : (fun j : Fin 1 ↦ x j.succ) = fun _ ↦ false := by
        ext j; fin_cases j; exact hx1
      rw [hk_false, htail, hμ₀_false, hpi1_real,
        tightBernoulli_real_false (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 6)]
      norm_num
    · have htail : (fun j : Fin 1 ↦ x j.succ) = fun _ ↦ true := by
        ext j; fin_cases j; exact hx1
      rw [hk_false, htail, hμ₀_false, hpi1_real,
        tightBernoulli_real_true (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2)]
      norm_num
    · have htail : (fun j : Fin 1 ↦ x j.succ) = fun _ ↦ false := by
        ext j; fin_cases j; exact hx1
      rw [hk_true, htail, hμ₀_true, hpi1_real, tightBernoulliRef_real_singleton]
      norm_num
    · have htail : (fun j : Fin 1 ↦ x j.succ) = fun _ ↦ true := by
        ext j; fin_cases j; exact hx1
      rw [hk_true, htail, hμ₀_true, hpi1_real, tightBernoulliRef_real_singleton]
      norm_num
  have hpair_real (a b : Fin 2 → Bool) (hab : a ≠ b) :
      μ.real ({a, b} : Set (Fin 2 → Bool)) = μ.real {a} + μ.real {b} := by
    rw [Set.insert_eq, measureReal_def,
      measure_union (Set.disjoint_singleton.mpr hab) (measurableSet_singleton b),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def]
  have hnonprod : μ ≠ Measure.pi fun i ↦ μ.map (Function.eval i) := by
    intro hpi
    have h0 : (μ.map (Function.eval (0 : Fin 2))).real {false} = 3 / 4 := by
      rw [measureReal_def,
        Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton false),
        ← measureReal_def, show (Function.eval (0 : Fin 2) ⁻¹' ({false} : Set Bool)) =
          {![false, false], ![false, true]} by
          ext y
          simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, Function.eval, funext_iff,
            Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          cases y 1 <;> simp,
        hpair_real _ _ (by simp [funext_iff, Fin.forall_fin_two])]
      simp [hμ_sing_vals]
      norm_num
    have h1 : (μ.map (Function.eval (1 : Fin 2))).real {false} = 5 / 8 := by
      rw [measureReal_def,
        Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton false),
        ← measureReal_def, show (Function.eval (1 : Fin 2) ⁻¹' ({false} : Set Bool)) =
          {![false, false], ![true, false]} by
          ext y
          simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, Function.eval, funext_iff,
            Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          cases y 0 <;> simp,
        hpair_real _ _ (by simp [funext_iff, Fin.forall_fin_two])]
      simp [hμ_sing_vals]
      norm_num
    have hff := congrArg (fun m : Measure (Fin 2 → Bool) ↦ m.real {![false, false]}) hpi
    have hpi_ff :
        (Measure.pi fun i : Fin 2 ↦ μ.map (Function.eval i)).real {![false, false]} =
          15 / 32 := by
      have _ (i : Fin 2) : SigmaFinite (μ.map (Function.eval i)) := by
        have _ : IsFiniteMeasure (μ.map (Function.eval i)) :=
          ⟨by rw [Measure.map_apply (measurable_pi_apply i) .univ, preimage_univ, measure_univ]
              exact ENNReal.one_lt_top⟩
        infer_instance
      rw [measureReal_def, Measure.pi_singleton, Fin.prod_univ_two, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [h0, h1]
      norm_num
    rw [hpi_ff, hμ_sing_vals] at hff
    norm_num at hff
  have hkl_ne : klDiv μ ν ≠ ⊤ := by
    have hν : ∀ x : Fin 2 → Bool, ν {x} ≠ 0 := fun x ↦ by
      dsimp only [ν]
      rw [tightBernoulliRef_pi2_singleton]
      norm_num
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν]
    exact ENNReal.ofReal_ne_top
  have hν_sing (x : Fin 2 → Bool) : ν.real {x} = 1 / 4 :=
    tightBernoulliRef_pi2_real_singleton x
  have htv_real : tvDist μ ν = 1 / 2 := by
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, finTwo_bool_sum]
    simp only [hμ_sing_vals, hν_sing, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hetv_eq : etvDist μ ν = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_tvDist, htv_real]
  have haTV_eq : aTV μ ν = ENNReal.ofReal (2 / 3) := by
    dsimp only [ν]
    rw [tightProductMeasure_def]
    have hinf_le : μ₀ ⊓ tightBernoulliRef ≤ μ₀ := inf_le_left
    have hμ_ae := hμ_tail_ae.filter_mono (Measure.absolutelyContinuous_of_le hinf_le).ae_le
    have hν_ae := (tailCondKernel_pi_ae_eq (fun _ : Fin 2 ↦ tightBernoulliRef)).filter_mono
      (Measure.absolutelyContinuous_of_le (inf_le_right : μ₀ ⊓ tightBernoulliRef ≤
        tightBernoulliRef)).ae_le
    rw [aTV_eq_etvDist_add_lintegral μ (Measure.pi fun _ : Fin 2 ↦ tightBernoulliRef),
      hμ_head, headMeasure_pi]
    have hint_eq :
        ∫⁻ x₀, aTV (tailCondKernel μ x₀)
            (tailCondKernel (Measure.pi fun _ : Fin 2 ↦ tightBernoulliRef) x₀)
            ∂(μ₀ ⊓ tightBernoulliRef) =
          ∫⁻ x₀, aTV (κ_dep x₀) (tightProductMeasure 1 tightBernoulliRef)
            ∂(μ₀ ⊓ tightBernoulliRef) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hμ_ae, hν_ae] with x₀ hx1 hx2
      rw [hx1, hx2, tightProductMeasure_def]
    have hinv2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have hbool :
        ∫⁻ x₀, aTV (κ_dep x₀) (tightProductMeasure 1 tightBernoulliRef)
            ∂(μ₀ ⊓ tightBernoulliRef) =
          ENNReal.ofReal (1 / 6) := by
      rw [lintegral_fintype, Fintype.sum_bool]
      have hk_true : κ_dep true = tightProductMeasure 1 tightBernoulliRef := by
        simp [κ_dep, Kernel.piecewise_apply]
      have hk_false : κ_dep false = tightProductMeasure 1 (tightBernoulli (1 / 6)) := by
        simp [κ_dep, Kernel.piecewise_apply]
      have ha_true : aTV (κ_dep true) (tightProductMeasure 1 tightBernoulliRef) = 0 := by
        rw [hk_true, aTV_self]
      have ha_false : aTV (κ_dep false) (tightProductMeasure 1 tightBernoulliRef) =
          ENNReal.ofReal (1 / 3) := by
        rw [hk_false, aTV_tightProductMeasure 1 ⟨by norm_num, by norm_num⟩]
        norm_num
      have hmeet_false : (μ₀ ⊓ tightBernoulliRef) {false} = 2⁻¹ := by
        rw [Measure.inf_apply (measurableSet_singleton false)]
        refine le_antisymm ?_ (le_sInf fun m ⟨s, hm⟩ ↦ ?_)
        · refine sInf_le ⟨∅, ?_⟩
          simp [tightBernoulliRef_singleton]
        · subst hm
          by_cases hs : false ∈ s
          · have h1 : s ∩ {false} = {false} := by ext b; simp [hs]
            rw [h1]
            have hle : (2⁻¹ : ℝ≥0∞) ≤ μ₀ {false} := by
              have hval : μ₀ {false} = ENNReal.ofReal (3 / 4) := by
                dsimp only [μ₀]
                rw [tightBernoulli_false]
                norm_num
              rw [hval, hinv2]
              exact ENNReal.ofReal_le_ofReal (by norm_num)
            exact hle.trans le_self_add
          · have h1 : sᶜ ∩ {false} = {false} := by ext b; simp [hs]
            rw [h1, tightBernoulliRef_singleton]
            exact le_add_self
      rw [ha_true, zero_mul, zero_add, ha_false, hmeet_false, hinv2,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [hint_eq, hbool]
    dsimp only [μ₀]
    rw [etvDist_tightBernoulli ⟨by norm_num, by norm_num⟩,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hlt_etv : etvDist μ ν < aTV μ ν := by
    rw [hetv_eq, haTV_eq]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
  exact ⟨μ, ν, hprob_μ, hprob_ν, hnonprod, hkl_ne, hetv_eq, haTV_eq, hlt_etv,
    toReal_aTV_le_sqrt_mul_sqrt_klDiv μ ν hkl_ne⟩

/-- **1-period equality witness**: for `n = 1` and `ε ∈ [0, 1 / 2]`, `aTV` and `etvDist` coincide
and both equal `ENNReal.ofReal (2 * ε)`. -/
theorem aTV_eq_etvDist_finOne_tightBernoulli {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    aTV (tightProductMeasure 1 (tightBernoulli ε)) (tightProductMeasure 1 tightBernoulliRef) =
      etvDist (tightProductMeasure 1 (tightBernoulli ε))
        (tightProductMeasure 1 tightBernoulliRef) ∧
      aTV (tightProductMeasure 1 (tightBernoulli ε)) (tightProductMeasure 1 tightBernoulliRef) =
        ENNReal.ofReal (2 * ε) := by
  have _ : IsProbabilityMeasure (tightBernoulli ε) :=
    isProbabilityMeasure_tightBernoulli_of_mem_Icc hε
  refine ⟨aTV_n1 _ _, ?_⟩
  rw [aTV_tightProductMeasure 1 hε]
  congr 1
  ring

end Witnesses

end Papers.arxiv_2506_22106
