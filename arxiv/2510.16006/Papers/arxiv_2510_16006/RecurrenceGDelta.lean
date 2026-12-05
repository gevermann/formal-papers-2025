module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. Kozyreva, V. V. Ryzhikov, "Generic
   extensions are recurrent for aperiodic probability automorphisms", arXiv:2510.16006,
   https://arxiv.org/abs/2510.16006. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2510_16006.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Monoid

/-!
# Lower Semicontinuity, Openness of Recurrence Sublevel Sets, and $G_\delta$ Recurrence

This module establishes Lemma 2, the $G_\delta$ half of Theorem 2, and the sharp
lower-semicontinuity repair of Kozyreva and Ryzhikov (`arXiv:2510.16006`,
`kr.tex`, Section 3):
1. **Lower semicontinuity of the recurrence measure functional**
   (`lowerSemicontinuous_recurrenceMeasure`): for every `m, n : ℕ` and measurable `A ⊆ Ω`, the
   functional `φ(R) = (μ({x ∈ A | ρ(C(x, n, R), Id) < 1 / m})).toReal` is lower semicontinuous on
   `skewExtensions S`, proved by upward monotone approximation, tail truncation of the Halmos
   distance, Markov's inequality, and the exact $L^1$ fiber-distance identities for skew-product
   cocycles.
2. **Openness of recurrence sublevel sets** (`isOpen_recurrenceLevelSet`): for every `m, n : ℕ`
   and measurable `A ⊆ Ω`, the sublevel set `U_{m, n}(A) = {R ∈ skewExtensions S | 0 < φ(R)}`
   is open in the weak topology on `skewExtensions S`, deduced directly from
   `lowerSemicontinuous_recurrenceMeasure`.
3. **$G_\delta$ structure of recurrent extensions** (`isGδ_recurrentExtensionsOn` and
   `lemma_2_isGδ_recurrentExtensions`): `Rec(S, A)` and `Rec(S)` are $G_\delta$ subsets of
   `skewExtensions S`.
4. **Counterexample to the continuity claim at `kr.tex:157`** (`not_continuous_recurrenceMeasure`):
   while `φ(R)` is lower semicontinuous and `U_{m, n}(A) = {R | 0 < φ(R)}` is open (so Lemma 2
   holds unconditionally), `φ(R)` itself fails to be continuous because the strict sublevel
   condition `< 1 / m` can drop discontinuously when `ρ(C(x, n, R), Id)` hits `1 / m` on a set of
   positive measure.

## Main declarations

- `Papers.«arxiv-2510.16006».lowerSemicontinuous_recurrenceMeasure`:
  lower semicontinuity of `recurrenceMeasure a s m n A` on `skewExtensions S`.
- `Papers.«arxiv-2510.16006».isOpen_recurrenceLevelSet`:
  openness of `recurrenceLevelSet a s m n A S`.
- `Papers.«arxiv-2510.16006».isGδ_recurrentExtensionsOn`: `IsGδ (recurrentExtensionsOn a s S A)`.
- `Papers.«arxiv-2510.16006».lemma_2_isGδ_recurrentExtensions`:
  `IsGδ (recurrentExtensions a s S)` (Lemma 2).
- `Papers.«arxiv-2510.16006».not_continuous_recurrenceMeasure`: explicit counterexample on
  `(UnitAddCircle, AddCircle.haarAddCircle)` refuting continuity of `recurrenceMeasure`.

## Source correspondence

`kr.tex` (`arXiv:2510.16006`):
- Section 3 (`kr.tex:155-157`): `lowerSemicontinuous_recurrenceMeasure` (sharp lower-semicontinuity
  repair of the false continuity claim for `φ(R)` at `kr.tex:157`) and
  `isOpen_recurrenceLevelSet`.
- Section 3 (`kr.tex:149-160`, `kr.tex:182-196`): `isGδ_recurrentExtensionsOn`,
  `lemma_2_isGδ_recurrentExtensions`.

## Formalization notes

At `kr.tex:157`, the proof of Lemma 2 asserts that `U_{m, n}` is open because
`φ(R) = μ({x : ρ(C(x, n, R), Id) < 1 / m})` depends continuously on `R`. Because the sublevel
condition `< 1 / m` is strict, `φ(R)` is lower semicontinuous rather than continuous (jumping down
when `ρ(C(x, n, R), Id)` hits `1 / m` on a set of positive measure). Theorem
`not_continuous_recurrenceMeasure` constructs an explicit counterexample on the unit circle,
Theorem `lowerSemicontinuous_recurrenceMeasure` establishes the sharp lower-semicontinuity repair,
and `isOpen_recurrenceLevelSet` derives openness of `U_{m, n}(A)` directly from it.
-/

public section

namespace Papers.arxiv_2510_16006

open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal symmDiff Topology

/-! ### 1. Openness of Recurrence Sublevel Sets and Lemma 2 -/

section OpenAndGDelta

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [StandardBorelSpace Ω] in
private lemma halmosDist_tail_le (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) (M : ℕ) :
    ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (M + 1)) *
      (dist (Φ (a (i + (M + 1)))) (Ψ (a (i + (M + 1)))) +
        dist (Φ⁻¹ (a (i + (M + 1)))) (Ψ⁻¹ (a (i + (M + 1))))) ≤
    (4 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
  have hterm_le : ∀ i : ℕ,
      (1 / 2 : ℝ) ^ (i + (M + 1)) *
        (dist (Φ (a (i + (M + 1)))) (Ψ (a (i + (M + 1)))) +
          dist (Φ⁻¹ (a (i + (M + 1)))) (Ψ⁻¹ (a (i + (M + 1))))) ≤
      (1 / 2 : ℝ) ^ (M + 1) * ((1 / 2 : ℝ) ^ i * 2) := fun i ↦ by
    have hd : ∀ u v : MeasureAlgebra μ, dist u v ≤ 1 := fun u v ↦ by
      rw [MeasureAlgebra.dist_eq, ← ENNReal.toReal_one, ← measure_univ (μ := μ),
        ← MeasureAlgebra.measure_top (μ := μ)]
      exact ENNReal.toReal_mono (measure_ne_top μ univ) (MeasureAlgebra.measure_mono le_top)
    calc (1 / 2 : ℝ) ^ (i + (M + 1)) *
          (dist (Φ (a (i + (M + 1)))) (Ψ (a (i + (M + 1)))) +
            dist (Φ⁻¹ (a (i + (M + 1)))) (Ψ⁻¹ (a (i + (M + 1)))))
      _ ≤ (1 / 2 : ℝ) ^ (M + 1) * ((1 / 2 : ℝ) ^ i * 2) := by
          have h1 := hd (Φ (a (i + (M + 1)))) (Ψ (a (i + (M + 1))))
          have h2 := hd (Φ⁻¹ (a (i + (M + 1)))) (Ψ⁻¹ (a (i + (M + 1))))
          have hp : 0 ≤ (1 / 2 : ℝ) ^ (i + (M + 1)) := by positivity
          calc (1 / 2 : ℝ) ^ (i + (M + 1)) *
                (dist (Φ (a (i + (M + 1)))) (Ψ (a (i + (M + 1)))) +
                  dist (Φ⁻¹ (a (i + (M + 1)))) (Ψ⁻¹ (a (i + (M + 1)))))
              ≤ (1 / 2 : ℝ) ^ (i + (M + 1)) * 2 :=
                mul_le_mul_of_nonneg_left (by linarith) hp
            _ = (1 / 2 : ℝ) ^ (M + 1) * ((1 / 2 : ℝ) ^ i * 2) := by
                rw [pow_add]; ring
  have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (M + 1) * ((1 / 2 : ℝ) ^ i * 2)) :=
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right 2).mul_left _
  have hsumm_shift := (summable_nat_add_iff (M + 1)).mpr
    (MeasureAlgebraAut.summable_halmosDist_term a Φ Ψ)
  calc ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (M + 1)) *
        (dist (Φ (a (i + (M + 1)))) (Ψ (a (i + (M + 1)))) +
          dist (Φ⁻¹ (a (i + (M + 1)))) (Ψ⁻¹ (a (i + (M + 1)))))
      ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (M + 1) * ((1 / 2 : ℝ) ^ i * 2) :=
        hsumm_shift.tsum_le_tsum hterm_le hgeom
    _ = (4 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
        rw [tsum_mul_left, tsum_mul_right,
          tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        ring

private lemma integral_extensionCocycle_dist_eq
    (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ}
    (R R₀ : ↥(MeasureAlgebraAut.skewExtensions S)) (n i : ℕ) :
    (∫ x, dist (extensionCocycle (baseRealization S) R x n (a i))
        (extensionCocycle (baseRealization S) R₀ x n (a i)) ∂μ) +
      (∫ x, dist ((extensionCocycle (baseRealization S) R x n)⁻¹ (a i))
        ((extensionCocycle (baseRealization S) R₀ x n)⁻¹ (a i)) ∂μ) =
    dist (((R : MeasureAlgebraAut (μ.prod μ)) ^ n) (MeasureAlgebra.sndProd μ (a i)))
        (((R₀ : MeasureAlgebraAut (μ.prod μ)) ^ n) (MeasureAlgebra.sndProd μ (a i))) +
      dist (((R : MeasureAlgebraAut (μ.prod μ))⁻¹ ^ n) (MeasureAlgebra.sndProd μ (a i)))
        (((R₀ : MeasureAlgebraAut (μ.prod μ))⁻¹ ^ n) (MeasureAlgebra.sndProd μ (a i))) := by
  have h1 := MeasureAlgebraAut.integral_dist_pow_skewProdAut_sndProd
    (hτ₁ := measurable_fiberAut R) (hτ₂ := measurable_fiberAut R₀)
    (baseRealization S) (baseRealizationInv S)
    (measurePreserving_baseRealization S) (measurePreserving_baseRealizationInv S)
    (baseRealizationInv_comp_ae S) (baseRealization_comp_inv_ae S)
    (baseRealization_alg S) n (a i)
  have h2 := MeasureAlgebraAut.integral_dist_inv_pow_skewProdAut_sndProd
    (hτ₁ := measurable_fiberAut R) (hτ₂ := measurable_fiberAut R₀)
    (baseRealization S) (baseRealizationInv S)
    (measurePreserving_baseRealization S) (measurePreserving_baseRealizationInv S)
    (baseRealizationInv_comp_ae S) (baseRealization_comp_inv_ae S)
    (baseRealization_alg S) n (a i)
  rw [skewProdAut_fiberAut R, skewProdAut_fiberAut R₀] at h1 h2
  simp_rw [extensionCocycle_def]
  exact congrArg₂ (· + ·) h1 h2

private lemma integrable_halmosDist_term_cocycle
    (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ}
    (R R₀ : ↥(MeasureAlgebraAut.skewExtensions S)) (n i : ℕ) :
    Integrable (fun x : Ω ↦
      dist (extensionCocycle (baseRealization S) R x n (a i))
        (extensionCocycle (baseRealization S) R₀ x n (a i))) μ ∧
    Integrable (fun x : Ω ↦
      dist ((extensionCocycle (baseRealization S) R x n)⁻¹ (a i))
        ((extensionCocycle (baseRealization S) R₀ x n)⁻¹ (a i))) μ := by
  let _ : MeasurableSpace (MeasureAlgebra μ) := borel (MeasureAlgebra μ)
  have : BorelSpace (MeasureAlgebra μ) := ⟨rfl⟩
  have hmeasR := measurable_extensionCocycle (measurePreserving_baseRealization S).measurable R n
  have hmeasR₀ := measurable_extensionCocycle (measurePreserving_baseRealization S).measurable R₀ n
  have hint : ∀ {σ₁ σ₂ : Ω → MeasureAlgebraAut μ}, Measurable σ₁ → Measurable σ₂ →
      Integrable (fun x : Ω ↦ dist (σ₁ x (a i)) (σ₂ x (a i))) μ := fun h1 h2 ↦
    (integrable_const (1 : ℝ)).mono'
      (continuous_dist.measurable.comp
        (((MeasureAlgebraAut.continuous_eval (a i)).measurable.comp h1).prodMk
          ((MeasureAlgebraAut.continuous_eval (a i)).measurable.comp h2))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg dist_nonneg, MeasureAlgebra.dist_eq, ← ENNReal.toReal_one,
          ← measure_univ (μ := μ), ← MeasureAlgebra.measure_top (μ := μ)]
        exact ENNReal.toReal_mono (measure_ne_top μ univ) (MeasureAlgebra.measure_mono le_top))
  exact ⟨hint hmeasR hmeasR₀, hint hmeasR.inv hmeasR₀.inv⟩

/-- **Lower semicontinuity of the recurrence measure functional** (`arXiv:2510.16006`, Section 3):
for any `m, n : ℕ` and any measurable set `A ⊆ Ω`, the functional
`R ↦ recurrenceMeasure a s m n A R = (μ (D(m, n, R, A))).toReal` is lower semicontinuous in the
weak topology on `skewExtensions S`. -/
theorem lowerSemicontinuous_recurrenceMeasure (a : ℕ → MeasureAlgebra μ)
    {S : MeasureAlgebraAut μ} {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    (m n : ℕ) {A : Set Ω} (hA : MeasurableSet A) :
    LowerSemicontinuous (recurrenceMeasure (S := S) a s m n A) := by
  have hfun_eq : recurrenceMeasure (S := S) a s m n A =
      recurrenceMeasure (S := S) a (baseRealization S) m n A := by
    funext R
    simp only [recurrenceMeasure_def]
    rw [measure_recurrenceFiberSet_congr_realization a hs (measurePreserving_baseRealization S)
      hs_alg (baseRealization_alg S) m n R A]
  rw [hfun_eq]
  let s₀ := baseRealization S
  have hs₀ := measurePreserving_baseRealization S
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : recurrenceMeasure (S := S) a s₀ 0 n A = fun _ ↦ 0 := by
      funext R
      rw [recurrenceMeasure_def, show recurrenceFiberSet a s₀ 0 n R A = ∅ from by
        ext x
        simp only [mem_recurrenceFiberSet_iff, Nat.cast_zero, div_zero, mem_empty_iff_false,
          iff_false, not_and, not_lt]
        exact fun _ ↦ MeasureAlgebraAut.halmosDist_nonneg a _ _, measure_empty,
        ENNReal.toReal_zero]
    rw [hzero]
    exact lowerSemicontinuous_const
  intro R₀ y hy
  rcases lt_or_ge y 0 with hy_neg | hy_nonneg
  · exact Filter.Eventually.of_forall fun R ↦
      hy_neg.trans_le (recurrenceMeasure_nonneg a s₀ m n A R)
  let Ek : ℕ → Set Ω := fun k ↦
    {x ∈ A | MeasureAlgebraAut.halmosDist a (extensionCocycle s₀ R₀ x n) 1 +
      1 / ((k : ℝ) + 1) ≤ (1 : ℝ) / m}
  have hEk_mono : Monotone Ek := by
    intro j k hjk x hx
    refine ⟨hx.1, ?_⟩
    have hdiv : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    linarith [hx.2]
  have hunion : ⋃ k : ℕ, Ek k = recurrenceFiberSet a s₀ m n R₀ A := by
    ext x
    simp only [mem_iUnion, mem_recurrenceFiberSet_iff, Ek, mem_sep_iff]
    refine ⟨fun ⟨k, hxA, hle⟩ ↦ ⟨hxA, ?_⟩, fun ⟨hxA, hlt⟩ ↦ ?_⟩
    · have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨k, hxA, by linarith⟩
  have htend : Tendsto (fun k : ℕ ↦ μ (Ek k)) atTop
      (𝓝 (μ (recurrenceFiberSet a s₀ m n R₀ A))) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hEk_mono
  have hy_lt_enn : ENNReal.ofReal y < μ (recurrenceFiberSet a s₀ m n R₀ A) := by
    rw [recurrenceMeasure_def] at hy
    exact (ENNReal.ofReal_lt_iff_lt_toReal hy_nonneg (measure_ne_top μ _)).mpr hy
  obtain ⟨k, hk_lt⟩ := (htend.eventually (Ioi_mem_nhds hy_lt_enn)).exists
  let E : Set Ω := Ek k
  let η : ℝ := 1 / ((k : ℝ) + 1)
  have hη : 0 < η := by positivity
  have hE_meas : MeasurableSet E := by
    have hm1 : Measurable (fun x : Ω ↦
        MeasureAlgebraAut.halmosDist a (extensionCocycle s₀ R₀ x n) 1 + η) :=
      ((continuous_halmosDist_one a).measurable.comp
        (measurable_extensionCocycle hs₀.measurable R₀ n)).add measurable_const
    exact hA.inter (hm1 measurableSet_Iic)
  have hy_lt_E : y < (μ E).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hy_nonneg (measure_ne_top μ E)).mp hk_lt
  let δ : ℝ := (μ E).toReal - y
  have hδ : 0 < δ := sub_pos.mpr hy_lt_E
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η / 8 by positivity)
  have hM_tail_bound : (4 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) < η / 2 := by
    have hpow : (1 / 2 : ℝ) ^ (M + 1) ≤ 1 / ((M : ℝ) + 1) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
    have hlt : (4 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) ≤ 4 * (1 / ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith
  let f : ↥(MeasureAlgebraAut.skewExtensions S) → ℝ := fun R ↦
    ∑ i ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ i *
      (dist (((R : MeasureAlgebraAut (μ.prod μ)) ^ n) (MeasureAlgebra.sndProd μ (a i)))
          (((R₀ : MeasureAlgebraAut (μ.prod μ)) ^ n) (MeasureAlgebra.sndProd μ (a i))) +
        dist (((R : MeasureAlgebraAut (μ.prod μ))⁻¹ ^ n) (MeasureAlgebra.sndProd μ (a i)))
          (((R₀ : MeasureAlgebraAut (μ.prod μ))⁻¹ ^ n) (MeasureAlgebra.sndProd μ (a i))))
  have hf_cont : Continuous f := by
    have hterm : ∀ i : ℕ, Continuous (fun R : ↥(MeasureAlgebraAut.skewExtensions S) ↦
        (1 / 2 : ℝ) ^ i *
          (dist (((R : MeasureAlgebraAut (μ.prod μ)) ^ n) (MeasureAlgebra.sndProd μ (a i)))
              (((R₀ : MeasureAlgebraAut (μ.prod μ)) ^ n) (MeasureAlgebra.sndProd μ (a i))) +
            dist (((R : MeasureAlgebraAut (μ.prod μ))⁻¹ ^ n) (MeasureAlgebra.sndProd μ (a i)))
              (((R₀ : MeasureAlgebraAut (μ.prod μ))⁻¹ ^ n)
                (MeasureAlgebra.sndProd μ (a i))))) := fun i ↦
      continuous_const.mul (Continuous.add
        (((MeasureAlgebraAut.continuous_eval (MeasureAlgebra.sndProd μ (a i))).comp
          ((continuous_pow n).comp continuous_subtype_val)).dist continuous_const)
        (((MeasureAlgebraAut.continuous_eval (MeasureAlgebra.sndProd μ (a i))).comp
          ((continuous_pow n).comp (continuous_inv.comp continuous_subtype_val))).dist
            continuous_const))
    change Continuous (fun R ↦ ∑ i ∈ Finset.range (M + 1), _)
    induction Finset.range (M + 1) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact Continuous.add (hterm j) ih
  have hf_R₀ : f R₀ = 0 := by simp [f]
  let W : Set ↥(MeasureAlgebraAut.skewExtensions S) := f ⁻¹' Iio ((η / 2) * δ)
  have hW_mem : W ∈ 𝓝 R₀ :=
    (isOpen_Iio.preimage hf_cont).mem_nhds (by simp [hf_R₀, mul_pos (half_pos hη) hδ])
  refine Filter.mem_of_superset hW_mem fun R hR ↦ ?_
  let B : Set Ω := {x ∈ E |
    η ≤ MeasureAlgebraAut.halmosDist a (extensionCocycle s₀ R x n) (extensionCocycle s₀ R₀ x n)}
  have hB_meas : MeasurableSet B := by
    let _ : MeasurableSpace (MeasureAlgebra μ) := borel (MeasureAlgebra μ)
    have : BorelSpace (MeasureAlgebra μ) := ⟨rfl⟩
    have hmeasR := measurable_extensionCocycle hs₀.measurable R n
    have hmeasR₀ := measurable_extensionCocycle hs₀.measurable R₀ n
    have hterm_meas : ∀ i : ℕ, Measurable (fun x : Ω ↦ (1 / 2 : ℝ) ^ i *
        (dist (extensionCocycle s₀ R x n (a i)) (extensionCocycle s₀ R₀ x n (a i)) +
          dist ((extensionCocycle s₀ R x n)⁻¹ (a i)) ((extensionCocycle s₀ R₀ x n)⁻¹ (a i)))) :=
      fun i ↦ measurable_const.mul ((continuous_dist.measurable.comp
        (((MeasureAlgebraAut.continuous_eval (a i)).measurable.comp hmeasR).prodMk
          ((MeasureAlgebraAut.continuous_eval (a i)).measurable.comp hmeasR₀))).add
        (continuous_dist.measurable.comp
          (((MeasureAlgebraAut.continuous_eval (a i)).measurable.comp hmeasR.inv).prodMk
            ((MeasureAlgebraAut.continuous_eval (a i)).measurable.comp hmeasR₀.inv))))
    have hm2 : Measurable (fun x : Ω ↦
        MeasureAlgebraAut.halmosDist a (extensionCocycle s₀ R x n) (extensionCocycle s₀ R₀ x n)) :=
      measurable_of_tendsto_metrizable
        (fun K ↦ Finset.measurable_sum _ fun i _ ↦ hterm_meas i)
        (tendsto_pi_nhds.mpr fun x ↦ (MeasureAlgebraAut.summable_halmosDist_term a
          (extensionCocycle s₀ R x n) (extensionCocycle s₀ R₀ x n)).hasSum.tendsto_sum_nat)
    exact hE_meas.inter (hm2 measurableSet_Ici)
  have hdiff_sub : E \ B ⊆ recurrenceFiberSet a s₀ m n R A := by
    intro x hx
    have hxE : x ∈ E := hx.1
    have hx_notB : x ∉ B := hx.2
    have hx_lt : MeasureAlgebraAut.halmosDist a
        (extensionCocycle s₀ R x n) (extensionCocycle s₀ R₀ x n) < η := by
      by_contra hge
      push Not at hge
      exact hx_notB ⟨hxE, hge⟩
    rw [mem_recurrenceFiberSet_iff]
    refine ⟨hxE.1, ?_⟩
    calc MeasureAlgebraAut.halmosDist a (extensionCocycle s₀ R x n) 1
        ≤ MeasureAlgebraAut.halmosDist a (extensionCocycle s₀ R x n) (extensionCocycle s₀ R₀ x n) +
            MeasureAlgebraAut.halmosDist a (extensionCocycle s₀ R₀ x n) 1 :=
          MeasureAlgebraAut.halmosDist_triangle a _ _ _
      _ < η + MeasureAlgebraAut.halmosDist a (extensionCocycle s₀ R₀ x n) 1 :=
          add_lt_add_left hx_lt _
      _ ≤ (1 : ℝ) / m := by linarith [hxE.2]
  let g : Ω → ℝ := fun x ↦
    ∑ i ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ i *
      (dist (extensionCocycle s₀ R x n (a i)) (extensionCocycle s₀ R₀ x n (a i)) +
        dist ((extensionCocycle s₀ R x n)⁻¹ (a i)) ((extensionCocycle s₀ R₀ x n)⁻¹ (a i)))
  have hg_nonneg : ∀ x : Ω, 0 ≤ g x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (add_nonneg dist_nonneg dist_nonneg)
  have hg_meas : Measurable g := by
    let _ : MeasurableSpace (MeasureAlgebra μ) := borel (MeasureAlgebra μ)
    have : BorelSpace (MeasureAlgebra μ) := ⟨rfl⟩
    have hmeasR := measurable_extensionCocycle hs₀.measurable R n
    have hmeasR₀ := measurable_extensionCocycle hs₀.measurable R₀ n
    refine Finset.measurable_sum _ fun i _ ↦
      (measurable_const.mul ((continuous_dist.measurable.comp
        (((MeasureAlgebraAut.continuous_eval (a i)).measurable.comp hmeasR).prodMk
          ((MeasureAlgebraAut.continuous_eval (a i)).measurable.comp hmeasR₀))).add
        (continuous_dist.measurable.comp
          (((MeasureAlgebraAut.continuous_eval (a i)).measurable.comp hmeasR.inv).prodMk
            ((MeasureAlgebraAut.continuous_eval (a i)).measurable.comp hmeasR₀.inv)))))
  have hg_int_eq : Integrable g μ ∧ ∫ x, g x ∂μ = f R := by
    dsimp only [g, f]
    induction Finset.range (M + 1) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      obtain ⟨hi1, hi2⟩ := integrable_halmosDist_term_cocycle a R R₀ n j
      have hj_int : Integrable (fun x ↦ (1 / 2 : ℝ) ^ j *
          (dist (extensionCocycle s₀ R x n (a j)) (extensionCocycle s₀ R₀ x n (a j)) +
            dist ((extensionCocycle s₀ R x n)⁻¹ (a j))
              ((extensionCocycle s₀ R₀ x n)⁻¹ (a j)))) μ :=
        (hi1.add hi2).const_mul ((1 / 2 : ℝ) ^ j)
      simp only [Finset.sum_insert hj]
      refine ⟨hj_int.add ih.1, ?_⟩
      rw [integral_add hj_int ih.1, integral_const_mul, integral_add hi1 hi2,
        integral_extensionCocycle_dist_eq a R R₀ n j, ih.2]
  have hB_ge : ∀ x ∈ B, η / 2 ≤ g x := by
    intro x hx
    have hsplit : MeasureAlgebraAut.halmosDist a
        (extensionCocycle s₀ R x n) (extensionCocycle s₀ R₀ x n) =
        g x + ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (M + 1)) *
          (dist (extensionCocycle s₀ R x n (a (i + (M + 1))))
              (extensionCocycle s₀ R₀ x n (a (i + (M + 1)))) +
            dist ((extensionCocycle s₀ R x n)⁻¹ (a (i + (M + 1))))
              ((extensionCocycle s₀ R₀ x n)⁻¹ (a (i + (M + 1))))) :=
      ((MeasureAlgebraAut.summable_halmosDist_term a
        (extensionCocycle s₀ R x n) (extensionCocycle s₀ R₀ x n)).sum_add_tsum_nat_add (M + 1)).symm
    have htail_lt : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (M + 1)) *
        (dist (extensionCocycle s₀ R x n (a (i + (M + 1))))
            (extensionCocycle s₀ R₀ x n (a (i + (M + 1)))) +
          dist ((extensionCocycle s₀ R x n)⁻¹ (a (i + (M + 1))))
            ((extensionCocycle s₀ R₀ x n)⁻¹ (a (i + (M + 1))))) < η / 2 :=
      lt_of_le_of_lt
        (halmosDist_tail_le a (extensionCocycle s₀ R x n) (extensionCocycle s₀ R₀ x n) M)
        hM_tail_bound
    linarith [hx.2]
  have hmarkov_enn : ENNReal.ofReal (η / 2) * μ B ≤ ENNReal.ofReal (f R) := by
    have hsub_ge : B ⊆ {x : Ω | ENNReal.ofReal (η / 2) ≤ ENNReal.ofReal (g x)} :=
      fun x hx ↦ ENNReal.ofReal_le_ofReal (hB_ge x hx)
    calc ENNReal.ofReal (η / 2) * μ B
        ≤ ENNReal.ofReal (η / 2) * μ {x : Ω | ENNReal.ofReal (η / 2) ≤ ENNReal.ofReal (g x)} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub_ge) (by positivity)
      _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
          mul_meas_ge_le_lintegral (ENNReal.measurable_ofReal.comp hg_meas) (ENNReal.ofReal (η / 2))
      _ = ENNReal.ofReal (∫ x, g x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hg_int_eq.1 (Eventually.of_forall hg_nonneg)).symm
      _ = ENNReal.ofReal (f R) := by rw [hg_int_eq.2]
  have hfR_nonneg : 0 ≤ f R :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (add_nonneg dist_nonneg dist_nonneg)
  have hmarkov_real : (η / 2) * (μ B).toReal ≤ f R := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hfR_nonneg] at htoReal
  have hB_toReal_lt : (μ B).toReal < δ := by
    nlinarith [show f R < (η / 2) * δ from hR]
  have hdiff_toReal : (μ (E \ B)).toReal = (μ E).toReal - (μ B).toReal := by
    have hBE : B ⊆ E := fun _ h ↦ h.1
    rw [measure_sdiff hBE hB_meas.nullMeasurableSet (measure_ne_top μ B),
      ENNReal.toReal_sub_of_le (measure_mono hBE) (measure_ne_top μ E)]
  change y < recurrenceMeasure a s₀ m n A R
  rw [recurrenceMeasure_def]
  have hmono : (μ (E \ B)).toReal ≤ (μ (recurrenceFiberSet a s₀ m n R A)).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hdiff_sub)
  linarith

/-- **Openness of recurrence sublevel sets** (`arXiv:2510.16006`, Section 3): for any `m, n : ℕ`
and any measurable set `A ⊆ Ω`, the sublevel set
`U_{m, n}(A) = {R ∈ skewExtensions S | 0 < μ (D(m, n, R, A))}` is open in the weak topology on
`skewExtensions S`. -/
theorem isOpen_recurrenceLevelSet (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ}
    {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    (m n : ℕ) {A : Set Ω} (hA : MeasurableSet A) :
    IsOpen (recurrenceLevelSet a s m n A S) := by
  rw [recurrenceLevelSet_def]
  exact (lowerSemicontinuous_recurrenceMeasure a hs hs_alg m n hA).isOpen_preimage 0

/-- **$G_\delta$ recurrence on measurable sets** (`arXiv:2510.16006`, Theorem 2): for every
measurable set `A ⊆ Ω`, the class `Rec(S, A)` of skew-product extensions recurrent on `A` is a
$G_\delta$ subset of `skewExtensions S`. -/
theorem isGδ_recurrentExtensionsOn (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ}
    {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    {A : Set Ω} (hA : MeasurableSet A) :
    IsGδ (recurrentExtensionsOn a s S A) := by
  rw [recurrentExtensionsOn_eq_iInter]
  refine IsGδ.iInter fun m ↦ IsGδ.iInter fun _ ↦ IsGδ.iInter fun N ↦ ?_
  refine IsOpen.isGδ ?_
  refine isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ ?_
  exact isOpen_recurrenceLevelSet a hs hs_alg m n hA

/-- **Lemma 2** (`arXiv:2510.16006`, Section 3): the class `Rec(S)` of recurrent skew-product
extensions of `S` is a $G_\delta$ subset of `skewExtensions S`. -/
theorem lemma_2_isGδ_recurrentExtensions (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ}
    {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB)) :
    IsGδ (recurrentExtensions a s S) := by
  rw [recurrentExtensions_eq_recurrentExtensionsOn_univ]
  exact isGδ_recurrentExtensionsOn a hs hs_alg MeasurableSet.univ

end OpenAndGDelta

/-! ### 2. Counterexample to Continuity of the Recurrence Measure Functional -/

section ContinuityCounterexample

@[instance_reducible]
private noncomputable def instMeasurableSpaceMultiplicativeReal :
    MeasurableSpace (Multiplicative ℝ) :=
  borel (Multiplicative ℝ)

attribute [local instance] instMeasurableSpaceMultiplicativeReal

private lemma instBorelSpaceMultiplicativeReal :
    BorelSpace (Multiplicative ℝ) :=
  ⟨rfl⟩

attribute [local instance] instBorelSpaceMultiplicativeReal

private lemma isAddHaarMeasure_haarAddCircle :
    Measure.IsAddHaarMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
  rw [← hvol]
  exact inferInstance

private noncomputable def circleRotAction :
    Multiplicative ℝ → UnitAddCircle → UnitAddCircle :=
  fun g x ↦ x + ((Multiplicative.toAdd g : ℝ) : UnitAddCircle)

private lemma isAEAction_circleRotAction :
    IsAEProbabilityPreservingAction circleRotAction AddCircle.haarAddCircle := by
  have _ := isAddHaarMeasure_haarAddCircle
  refine ⟨?_, EventuallyEq.of_eq (funext fun x ↦ by simp [circleRotAction]),
    fun g h ↦ EventuallyEq.of_eq (funext fun x ↦ by
      simp only [circleRotAction, toAdd_mul, AddCircle.coe_add, Function.comp_apply]
      abel),
    fun g ↦ measurePreserving_add_right AddCircle.haarAddCircle _⟩
  exact (continuous_snd.add ((AddCircle.continuous_mk' (p := (1 : ℝ))).comp
    (continuous_toAdd.comp continuous_fst))).measurable

private noncomputable def circleProdRotAction :
    Multiplicative ℝ → (UnitAddCircle × UnitAddCircle) → (UnitAddCircle × UnitAddCircle) :=
  fun g p ↦ (p.1, p.2 + ((Multiplicative.toAdd g : ℝ) : UnitAddCircle))

private lemma isAEAction_circleProdRotAction :
    IsAEProbabilityPreservingAction circleProdRotAction
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  have _ := isAddHaarMeasure_haarAddCircle
  refine ⟨?_, EventuallyEq.of_eq (funext fun p ↦ by simp [circleProdRotAction]),
    fun g h ↦ EventuallyEq.of_eq (funext fun p ↦ by
      simp only [circleProdRotAction, toAdd_mul, AddCircle.coe_add, Function.comp_apply,
        Prod.mk.injEq, true_and]
      abel),
    fun g ↦ (MeasurePreserving.id AddCircle.haarAddCircle).prod
      (measurePreserving_add_right AddCircle.haarAddCircle _)⟩
  exact ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).add
    ((AddCircle.continuous_mk' (p := (1 : ℝ))).comp
      (continuous_toAdd.comp continuous_fst)))).measurable

private lemma circleProdRotAut_eq_prodHom (θ : ℝ) :
    isAEAction_circleProdRotAction.toMeasureAlgebraAutHom (Multiplicative.ofAdd θ) =
      MeasureAlgebraAut.prodHom (1 : MeasureAlgebraAut AddCircle.haarAddCircle)
        (isAEAction_circleRotAction.toMeasureAlgebraAutHom (Multiplicative.ofAdd θ)) := by
  refine MeasureAlgebraAut.eq_on_prod_of_fstProd_sndProd (fun c ↦ ?_) (fun c ↦ ?_)
  · induction c using MeasureAlgebra.ind with | _ A hA =>
    rw [MeasureAlgebraAut.prodHom_fstProd, MeasureAlgebraAut.one_apply,
      MeasureAlgebra.fstProd_mk, isAEAction_circleProdRotAction.toMeasureAlgebraAutHom_apply]
    congr 1
  · induction c using MeasureAlgebra.ind with | _ B hB =>
    rw [MeasureAlgebraAut.prodHom_sndProd, isAEAction_circleRotAction.toMeasureAlgebraAutHom_apply,
      MeasureAlgebra.sndProd_mk, MeasureAlgebra.sndProd_mk,
      isAEAction_circleProdRotAction.toMeasureAlgebraAutHom_apply]
    congr 1

private lemma nontrivial_unitAddCircle : Nontrivial UnitAddCircle := by
  refine ⟨0, ↑((1 : ℝ) / 2), fun h ↦ ?_⟩
  have hmem : (1 : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact absurd ((AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h.symm) (by norm_num)

private lemma iterate_add_left_unitAddCircle (α : UnitAddCircle) (n : ℕ) (x : UnitAddCircle) :
    (α + ·)^[n] x = n • α + x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, succ_nsmul]
    abel

private lemma periodicPts_irrational_rotation_unitAddCircle :
    Function.periodicPts (((Real.sqrt 2 : ℝ) : UnitAddCircle) + ·) = ∅ := by
  ext x
  simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
    mem_empty_iff_false, iff_false, not_exists, not_and]
  intro n hn hfix
  rw [iterate_add_left_unitAddCircle, add_eq_right, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    AddCircle.coe_eq_zero_iff] at hfix
  rcases hfix with ⟨k, hk⟩
  rw [zsmul_eq_mul, mul_one] at hk
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrat : Real.sqrt 2 = ((k : ℚ) / (n : ℚ) : ℚ) := by
    push_cast
    exact eq_div_of_mul_eq hn0 (by linarith)
  exact irrational_sqrt_two ⟨(k : ℚ) / (n : ℚ), hrat.symm⟩

/-- **Counterexample to the continuity claim at `kr.tex:157`**: on `(UnitAddCircle,
AddCircle.haarAddCircle)` with aperiodic irrational rotation `S` by `√2`, a dense sequence
`a : ℕ → MeasureAlgebra μ`, `m = 1`, `n = 1`, and `A = Set.univ`, the recurrence measure
functional `R ↦ recurrenceMeasure a s 1 1 Set.univ R` is discontinuous. -/
theorem not_continuous_recurrenceMeasure :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (a : ℕ → MeasureAlgebra μ)
      (S : MeasureAlgebraAut μ) (s : Ω → Ω)
      (hs : MeasurePreserving s μ μ)
      (m n : ℕ) (A : Set Ω),
      DenseRange a ∧
      (∀ (B : Set Ω) (hB : MeasurableSet B),
        MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB)) ∧
      MeasureAlgebraAut.IsAperiodic S ∧
      0 < m ∧ 0 < n ∧ MeasurableSet A ∧ 0 < μ A ∧
      ¬ Continuous (recurrenceMeasure (S := S) a s m n A) := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hvol : (volume : Measure UnitAddCircle) = μ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
  let α : UnitAddCircle := (Real.sqrt 2 : ℝ)
  let s : UnitAddCircle → UnitAddCircle := (α + ·)
  let s_inv : UnitAddCircle → UnitAddCircle := (-α + ·)
  have hs : MeasurePreserving s μ μ := measurePreserving_add_left μ α
  have hs_inv : MeasurePreserving s_inv μ μ := measurePreserving_add_left μ (-α)
  have hss : s_inv ∘ s =ᵐ[μ] id := EventuallyEq.of_eq <| by ext x; simp [s, s_inv]
  have hs's : s ∘ s_inv =ᵐ[μ] id := EventuallyEq.of_eq <| by ext x; simp [s, s_inv]
  have hsap : MeasureTheory.IsAperiodic s μ :=
    MeasureTheory.IsAperiodic.of_periodicPts_eq_empty
      periodicPts_irrational_rotation_unitAddCircle
  let S : MeasureAlgebraAut μ :=
    MeasureAlgebraAut.ofMeasurePreserving s s_inv hs hs_inv hss hs's
  have hSap : MeasureAlgebraAut.IsAperiodic S :=
    (MeasureAlgebraAut.isAperiodic_ofMeasurePreserving_iff s s_inv hs hs_inv hss hs's).mpr hsap
  have hs_alg : ∀ (B : Set UnitAddCircle) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB) :=
    fun B hB ↦ (MeasureAlgebraAut.ofMeasurePreserving_apply s s_inv hs hs_inv hss hs's B hB).symm
  let B₀ : Set UnitAddCircle := Metric.closedBall (0 : UnitAddCircle) (1 / 8)
  have hB₀_meas : MeasurableSet B₀ := measurableSet_closedBall
  have hB₀_vol : μ B₀ = 1 / 4 := by
    rw [← hvol, AddCircle.volume_closedBall,
      show min (1 : ℝ) (2 * (1 / 8)) = (4 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  let b₀ : MeasureAlgebra μ := MeasureAlgebra.mk μ B₀ hB₀_meas
  let a : ℕ → MeasureAlgebra μ := fun k ↦ Nat.rec b₀ (fun n _ ↦ denseSeq (MeasureAlgebra μ) n) k
  have ha : DenseRange a := by
    rw [denseRange_iff_closure_range]
    refine Subset.antisymm (subset_univ _) ?_
    rw [← (denseRange_denseSeq (MeasureAlgebra μ)).closure_eq]
    exact closure_mono fun y ⟨m, hm⟩ ↦ ⟨m + 1, hm⟩
  have hofAdd_cont : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) :=
    continuous_ofAdd
  let rotAut : ℝ → MeasureAlgebraAut μ := fun θ ↦
    isAEAction_circleRotAction.toMeasureAlgebraAutHom (Multiplicative.ofAdd θ)
  have hrotAut_cont : Continuous rotAut :=
    isAEAction_circleRotAction.continuous_toMeasureAlgebraAutHom.comp hofAdd_cont
  have hdist_cont : Continuous (fun θ : ℝ ↦ MeasureAlgebraAut.halmosDist a (rotAut θ) 1) :=
    (continuous_halmosDist_one a).comp hrotAut_cont
  have hdist_zero : MeasureAlgebraAut.halmosDist a (rotAut 0) 1 = 0 := by
    have h0 : rotAut 0 = 1 := by simp [rotAut]
    rw [h0, MeasureAlgebraAut.halmosDist_self]
  have hdist_half : 1 ≤ MeasureAlgebraAut.halmosDist a (rotAut (1 / 2)) 1 := by
    let u : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
    have hu_add : u + u = 0 := by
      change ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = 0
      rw [← QuotientAddGroup.mk_add, show (1 / 2 : ℝ) + 1 / 2 = (1 : ℝ) by norm_num,
        AddCircle.coe_period]
    have hu_neg : -u = u := neg_eq_of_add_eq_zero_right hu_add
    have hnorm_u : (1 / 2 : ℝ) ≤ ‖u‖ := by
      have hcoe : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = |(1 / 2 : ℝ)| :=
        (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero (x := (1 / 2 : ℝ))).mpr
          (by norm_num)
      change (1 / 2 : ℝ) ≤ ‖((1 / 2 : ℝ) : UnitAddCircle)‖; rw [hcoe]; norm_num
    have hpre_B₀ : (fun x : UnitAddCircle ↦ x + u) ⁻¹' B₀ = Metric.closedBall u (1 / 8) := by
      ext x
      simp only [B₀, mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_zero]
      rw [show x + u = x - u by rw [sub_eq_add_neg, hu_neg]]
    have hdisj : Disjoint B₀ (Metric.closedBall u (1 / 8)) := by
      rw [Set.disjoint_left]; intro y hy1 hy2
      rw [Metric.mem_closedBall, dist_zero_right] at hy1
      rw [Metric.mem_closedBall, dist_eq_norm] at hy2
      have htri : ‖u‖ ≤ ‖y‖ + ‖y - u‖ := by
        calc ‖u‖ = ‖y - (y - u)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖y‖ + ‖y - u‖ := norm_sub_le _ _
      linarith
    have hdist_fwd : dist (rotAut (1 / 2) b₀) b₀ = 1 / 2 := by
      dsimp only [rotAut, b₀]
      rw [isAEAction_circleRotAction.toMeasureAlgebraAutHom_apply, MeasureAlgebra.dist_eq,
        ← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk]
      change (AddCircle.haarAddCircle (((fun x : UnitAddCircle ↦ x + u) ⁻¹' B₀) ∆ B₀)).toReal =
        1 / 2
      have hdisj_pre : Disjoint ((fun x : UnitAddCircle ↦ x + u) ⁻¹' B₀) B₀ := by
        rw [hpre_B₀]; exact hdisj.symm
      rw [hdisj_pre.symmDiff_eq_sup, measure_union hdisj_pre hB₀_meas,
        (measurePreserving_add_right μ u).measure_preimage hB₀_meas.nullMeasurableSet, hB₀_vol,
        ENNReal.toReal_add (by norm_num) (by norm_num)]
      norm_num
    have hdist_inv : dist ((rotAut (1 / 2))⁻¹ b₀) b₀ = 1 / 2 := by
      rw [← (rotAut (1 / 2)).dist_apply, MeasureAlgebraAut.apply_inv_apply, dist_comm, hdist_fwd]
    have h0 := MeasureAlgebraAut.halmosDist_term_le a (rotAut (1 / 2)) 1 0
    change (1 / 2 : ℝ) ^ 0 *
      (dist (rotAut (1 / 2) b₀) ((1 : MeasureAlgebraAut μ) b₀) +
        dist ((rotAut (1 / 2))⁻¹ b₀) ((1 : MeasureAlgebraAut μ)⁻¹ b₀)) ≤ _ at h0
    simp only [pow_zero, one_mul, MeasureAlgebraAut.one_apply, inv_one, hdist_fwd, hdist_inv] at h0
    linarith
  let S_hit : Set ℝ :=
    {θ ∈ Icc (0 : ℝ) (1 / 2) | 1 ≤ MeasureAlgebraAut.halmosDist a (rotAut θ) 1}
  have hS_hit_closed : IsClosed S_hit :=
    isClosed_Icc.inter (isClosed_le continuous_const hdist_cont)
  have hS_hit_ne : S_hit.Nonempty := ⟨1 / 2, ⟨by norm_num, le_rfl⟩, hdist_half⟩
  have hS_hit_bdd : BddBelow S_hit := ⟨0, fun _ h ↦ h.1.1⟩
  let θ₀ : ℝ := sInf S_hit
  have hθ₀_mem : θ₀ ∈ S_hit := hS_hit_closed.csInf_mem hS_hit_ne hS_hit_bdd
  have hθ₀_pos : 0 < θ₀ := by
    refine lt_of_le_of_ne hθ₀_mem.1.1 fun h0 ↦ ?_
    have h1 := hθ₀_mem.2; rw [← h0, hdist_zero] at h1; linarith
  have hθ_lt_one : ∀ θ : ℝ, 0 ≤ θ → θ < θ₀ →
      MeasureAlgebraAut.halmosDist a (rotAut θ) 1 < 1 := by
    intro θ hθ0 hθlt; by_contra hge; push Not at hge
    exact not_lt_of_ge (csInf_le hS_hit_bdd ⟨⟨hθ0, hθlt.le.trans hθ₀_mem.1.2⟩, hge⟩) hθlt
  let θseq : ℕ → ℝ := fun k ↦ (1 - 1 / ((k : ℝ) + 2)) * θ₀
  have hθseq_tendsto : Tendsto θseq atTop (𝓝 θ₀) := by
    have h1 : (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) =
        (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) ∘ (· + 1) := by
      ext k; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have hlim : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (h1 ▸ tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    simpa [θseq] using hlim.mul tendsto_const_nhds
  have hθseq_nonneg : ∀ k : ℕ, 0 ≤ θseq k := fun k ↦
    mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))) hθ₀_pos.le
  have hθseq_lt : ∀ k : ℕ, θseq k < θ₀ := fun k ↦ by
    simpa using mul_lt_mul_of_pos_right (sub_lt_self (1 : ℝ) (by positivity)) hθ₀_pos
  have hθ₀_eq_one : MeasureAlgebraAut.halmosDist a (rotAut θ₀) 1 = 1 :=
    le_antisymm (le_of_tendsto' (hdist_cont.continuousAt.tendsto.comp hθseq_tendsto) fun k ↦
      (hθ_lt_one (θseq k) (hθseq_nonneg k) (hθseq_lt k)).le) hθ₀_mem.2
  let R : ℝ → ↥(MeasureAlgebraAut.skewExtensions S) := fun θ ↦
    ⟨MeasureAlgebraAut.prodHom S (rotAut θ),
      MeasureAlgebraAut.prodHom_mem_skewExtensions S (rotAut θ)⟩
  have hR_cont : Continuous R := Continuous.subtype_mk
    (by
      have heq : (fun θ : ℝ ↦ MeasureAlgebraAut.prodHom S (rotAut θ)) =
          fun θ : ℝ ↦ MeasureAlgebraAut.prodHom S 1 *
            isAEAction_circleProdRotAction.toMeasureAlgebraAutHom (Multiplicative.ofAdd θ) :=
        funext fun θ ↦ by
          rw [circleProdRotAut_eq_prodHom θ, MeasureAlgebraAut.prodHom_mul, mul_one, one_mul]
      rw [heq]
      exact continuous_const.mul
        (isAEAction_circleProdRotAction.continuous_toMeasureAlgebraAutHom.comp hofAdd_cont)) _
  have hcoc_ae : ∀ θ : ℝ,
      (fun x : UnitAddCircle ↦ extensionCocycle s (R θ) x 1) =ᵐ[μ] fun _ ↦ rotAut θ := fun θ ↦ by
    have hsp : MeasureAlgebraAut.skewProdAut S
        (fun _ : UnitAddCircle ↦ rotAut θ) measurable_const =
        (R θ : MeasureAlgebraAut (μ.prod μ)) :=
      MeasureAlgebraAut.skewProdAut_const S (rotAut θ)
    have hfib : fiberAut (R θ) =ᵐ[μ] fun _ : UnitAddCircle ↦ rotAut θ :=
      MeasureAlgebraAut.ae_eq_of_skewProdAut_eq (S := S)
        (measurable_fiberAut (R θ)) measurable_const
        ((skewProdAut_fiberAut (R θ)).trans hsp.symm)
    filter_upwards [hfib] with x hx
    simp [extensionCocycle_succ, extensionCocycle_zero, hx]
  have hmeas_val : ∀ θ : ℝ, recurrenceMeasure a s 1 1 Set.univ (R θ) =
      (μ {x : UnitAddCircle | MeasureAlgebraAut.halmosDist a (rotAut θ) 1 < 1}).toReal := fun θ ↦ by
    rw [recurrenceMeasure_def]; congr 1; refine measure_congr ?_
    filter_upwards [hcoc_ae θ] with x hx
    simp only [mem_recurrenceFiberSet_iff, mem_univ, true_and, Nat.cast_one, div_one, hx]
  have hmeas_seq : ∀ k : ℕ, recurrenceMeasure a s 1 1 Set.univ (R (θseq k)) = 1 := fun k ↦ by
    rw [hmeas_val (θseq k), show {x : UnitAddCircle |
        MeasureAlgebraAut.halmosDist a (rotAut (θseq k)) 1 < 1} = Set.univ from by
      ext x; simp [hθ_lt_one (θseq k) (hθseq_nonneg k) (hθseq_lt k)],
      measure_univ, ENNReal.toReal_one]
  have hmeas_lim : recurrenceMeasure a s 1 1 Set.univ (R θ₀) = 0 := by
    rw [hmeas_val θ₀, show {x : UnitAddCircle |
        MeasureAlgebraAut.halmosDist a (rotAut θ₀) 1 < 1} = ∅ from by
      ext x; simp [hθ₀_eq_one], measure_empty, ENNReal.toReal_zero]
  refine ⟨UnitAddCircle, inferInstance, inferInstance, nontrivial_unitAddCircle, μ, hprob, a,
    S, s, hs, 1, 1, Set.univ, ha, hs_alg, hSap, Nat.one_pos, Nat.one_pos, MeasurableSet.univ,
    by simp, fun hcont ↦ ?_⟩
  have htend_one : Tendsto (fun k : ℕ ↦ recurrenceMeasure a s 1 1 Set.univ (R (θseq k)))
      atTop (𝓝 (recurrenceMeasure a s 1 1 Set.univ (R θ₀))) :=
    hcont.continuousAt.tendsto.comp (hR_cont.continuousAt.tendsto.comp hθseq_tendsto)
  simp only [hmeas_seq, hmeas_lim] at htend_one
  exact one_ne_zero (tendsto_nhds_unique htend_one tendsto_const_nhds).symm

end ContinuityCounterexample

end Papers.arxiv_2510_16006

end
