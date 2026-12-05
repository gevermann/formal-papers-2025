module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Random Operator-Valued Kernels
   and Moment Dilations", arXiv:2508.10321, https://arxiv.org/abs/2508.10321v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Standard Gaussian Product Measure and Finite Orthogonal Gaussian Sums

This module constructs the canonical infinite product of standard real Gaussian measures
`(ι → ℝ, ⨂_{i : ι} N(0, 1))` for an arbitrary (possibly uncountable) index type `ι` via
`Measure.infinitePi` and proves coordinate independence, orthogonality, `L^2` membership,
second-moment formulas, and Gaussian law for finite sums `∑_{i ∈ F} Z_i v_i`, used in Theorem 2,
Corollary 3, Remark 4, and Remark 5 of James Tian, *Random Operator-Valued Kernels and Moment
Dilations* (`arXiv:2508.10321v1`).

## Main declarations

* `Papers.arxiv_2508_10321.stdGaussianProduct`: standard Gaussian product measure
  `Measure.infinitePi (fun _ : ι ↦ gaussianReal 0 1)` on `ι → ℝ`.
* `Papers.arxiv_2508_10321.measurePreserving_eval_stdGaussianProduct` and
  `Papers.arxiv_2508_10321.measurePreserving_restrict_stdGaussianProduct`: measure-preserving
  coordinate and finite-set projections.
* `Papers.arxiv_2508_10321.indepFun_coord_stdGaussianProduct`: pairwise independence of
  distinct coordinates `ω ↦ ω i` and `ω ↦ ω j`.
* `Papers.arxiv_2508_10321.integral_norm_sq_finsetSum_coord`: second-moment identity
  `𝔼‖∑_{i ∈ F} Z_i v_i‖^2 = ∑_{i ∈ F} ‖v_i‖^2`.
* `Papers.arxiv_2508_10321.integral_inner_finsetSum_coord`: cross-covariance formula
  `𝔼[⟨a, ∑_{i ∈ F} Z_i u_i⟩ ⟨∑_{j ∈ F} Z_j v_j, b⟩] = ∑_{i ∈ F} ⟨a, u_i⟩ ⟨v_i, b⟩`.
* `Papers.arxiv_2508_10321.memLp_finsetSum_coord` and
  `Papers.arxiv_2508_10321.hasGaussianLaw_finsetSum_real_coord`: `L^2` membership and real
  Gaussian law of finite Gaussian sums.
-/

public section

namespace Papers.arxiv_2508_10321

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

section GaussianProductMeasure

/-- Standard Gaussian product measure `⨂_{i : ι} N(0, 1)` on `ι → ℝ` for an arbitrary index
type `ι`. -/
noncomputable def stdGaussianProduct (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi (fun _ : ι ↦ gaussianReal 0 1)

instance isProbabilityMeasure_stdGaussianProduct (ι : Type*) :
    IsProbabilityMeasure (stdGaussianProduct ι) := by
  dsimp [stdGaussianProduct]
  infer_instance

/-- Each coordinate evaluation `ω ↦ ω i` is measure-preserving from `stdGaussianProduct ι` to
`gaussianReal 0 1`. -/
theorem measurePreserving_eval_stdGaussianProduct {ι : Type*} (i : ι) :
    MeasurePreserving (Function.eval i) (stdGaussianProduct ι) (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (fun _ : ι ↦ gaussianReal 0 1) i

/-- Restriction `S.restrict` to a finite index set `S : Finset ι` is measure-preserving from
`stdGaussianProduct ι` to `Measure.pi (fun _ : S ↦ gaussianReal 0 1)`. -/
theorem measurePreserving_restrict_stdGaussianProduct {ι : Type*} (S : Finset ι) :
    MeasurePreserving S.restrict (stdGaussianProduct ι)
      (Measure.pi (fun _ : S ↦ gaussianReal 0 1)) :=
  ⟨Finset.measurable_restrict S,
    Measure.infinitePi_map_restrict (fun _ : ι ↦ gaussianReal 0 1)⟩

private lemma integral_comp_mp {α β G : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {g : β → G} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (φ x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hφ.map_eq] at hg ⊢
  exact (integral_map hφ.measurable.aemeasurable hg).symm

/-- Measurability and integrability of coordinate projections under `stdGaussianProduct ι`. -/
theorem integrable_coord_stdGaussianProduct {ι : Type*} (i : ι) :
    Integrable (fun ω : ι → ℝ ↦ ω i) (stdGaussianProduct ι) := by
  have hid : Integrable id (gaussianReal 0 1) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 (by simp))
  exact (measurePreserving_eval_stdGaussianProduct i).integrable_comp_of_integrable hid

private lemma integral_coord_stdGaussianProduct {ι : Type*} (i : ι) :
    (∫ ω : ι → ℝ, ω i ∂stdGaussianProduct ι) = 0 := by
  have hid : AEStronglyMeasurable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    aestronglyMeasurable_id
  have h1 : (∫ ω : ι → ℝ, id (Function.eval i ω) ∂stdGaussianProduct ι) =
      ∫ y : ℝ, id y ∂gaussianReal 0 1 :=
    integral_comp_mp (measurePreserving_eval_stdGaussianProduct i) hid
  simpa [Function.eval, integral_id_gaussianReal] using h1

/-- Square-integrability of coordinate projections under `stdGaussianProduct ι`. -/
theorem integrable_coord_sq_stdGaussianProduct {ι : Type*} (i : ι) :
    Integrable (fun ω : ι → ℝ ↦ ω i ^ 2) (stdGaussianProduct ι) := by
  have hid2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  exact (measurePreserving_eval_stdGaussianProduct i).integrable_comp_of_integrable hid2

/-- Second moment of each standard normal coordinate: `𝔼[Z_i^2] = 1`. -/
theorem integral_coord_sq_stdGaussianProduct {ι : Type*} (i : ι) :
    (∫ ω : ι → ℝ, ω i ^ 2 ∂stdGaussianProduct ι) = 1 := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by fun_prop
  have h1 : (∫ ω : ι → ℝ, (Function.eval i ω) ^ 2 ∂stdGaussianProduct ι) =
      ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 :=
    integral_comp_mp (measurePreserving_eval_stdGaussianProduct i) hm
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  change Var[fun x : ℝ ↦ x; gaussianReal 0 1] = ↑1 at hvar
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simp only [integral_id_gaussianReal, sub_zero] at hvar
  simpa [Function.eval] using h1.trans hvar

/-- Distinct coordinates of `stdGaussianProduct ι` are independent. -/
theorem indepFun_coord_stdGaussianProduct {ι : Type*} {i j : ι} (hij : i ≠ j) :
    (fun ω : ι → ℝ ↦ ω i) ⟂ᵢ[stdGaussianProduct ι] (fun ω : ι → ℝ ↦ ω j) := by
  classical
  let S : Finset ι := {i, j}
  have hmp := measurePreserving_restrict_stdGaussianProduct S
  have hind_S : iIndepFun (fun idx : S ↦ fun y : S → ℝ ↦ y idx)
      (Measure.pi (fun _ : S ↦ gaussianReal 0 1)) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  let iS : S := ⟨i, by simp [S]⟩
  let jS : S := ⟨j, by simp [S]⟩
  have hijS : iS ≠ jS := fun h ↦ hij (congrArg Subtype.val h)
  have hind_ij : (fun y : S → ℝ ↦ y iS) ⟂ᵢ[Measure.pi (fun _ : S ↦ gaussianReal 0 1)]
      (fun y : S → ℝ ↦ y jS) :=
    hind_S.indepFun hijS
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind_ij ⊢
  intro A B hA hB
  have h1 := hind_ij A B hA hB
  have hpreA :
      (fun ω : ι → ℝ ↦ ω i) ⁻¹' A = S.restrict ⁻¹' ((fun y : S → ℝ ↦ y iS) ⁻¹' A) := rfl
  have hpreB :
      (fun ω : ι → ℝ ↦ ω j) ⁻¹' B = S.restrict ⁻¹' ((fun y : S → ℝ ↦ y jS) ⁻¹' B) := rfl
  rw [hpreA, hpreB, ← Set.preimage_inter,
    hmp.measure_preimage (hA.preimage (measurable_pi_apply iS)).nullMeasurableSet,
    hmp.measure_preimage (hB.preimage (measurable_pi_apply jS)).nullMeasurableSet,
    hmp.measure_preimage
      ((hA.preimage (measurable_pi_apply iS)).inter
        (hB.preimage (measurable_pi_apply jS))).nullMeasurableSet]
  exact h1

private lemma integrable_coord_mul_stdGaussianProduct {ι : Type*} (i j : ι) :
    Integrable (fun ω : ι → ℝ ↦ ω i * ω j) (stdGaussianProduct ι) := by
  by_cases hij : i = j
  · subst hij
    simpa [sq] using integrable_coord_sq_stdGaussianProduct i
  · exact (indepFun_coord_stdGaussianProduct hij).integrable_mul
      (integrable_coord_stdGaussianProduct i) (integrable_coord_stdGaussianProduct j)

private lemma integral_coord_mul_stdGaussianProduct {ι : Type*} (i j : ι) :
    (∫ ω : ι → ℝ, ω i * ω j ∂stdGaussianProduct ι) = by
      classical exact if i = j then 1 else 0 := by
  classical
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← sq]
    exact integral_coord_sq_stdGaussianProduct i
  · simp only [hij, ↓reduceIte]
    exact (indepFun_coord_stdGaussianProduct hij).integral_mul_eq_mul_integral
      (integrable_coord_stdGaussianProduct i).aestronglyMeasurable
      (integrable_coord_stdGaussianProduct j).aestronglyMeasurable |>.trans
      (by rw [integral_coord_stdGaussianProduct i, zero_mul])

/-- Second moment of a finite orthogonal Gaussian sum:
`𝔼‖∑_{i ∈ F} Z_i v_i‖^2 = ∑_{i ∈ F} ‖v_i‖^2`. -/
theorem integral_norm_sq_finsetSum_coord {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : Finset ι) (v : ι → E) :
    (∫ ω : ι → ℝ, ‖∑ i ∈ F, (ω i : ℂ) • v i‖ ^ 2 ∂stdGaussianProduct ι) =
      ∑ i ∈ F, ‖v i‖ ^ 2 := by
  classical
  have hpoint (ω : ι → ℝ) :
      ((‖∑ i ∈ F, (ω i : ℂ) • v i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ F, ∑ j ∈ F, ((ω i * ω j : ℝ) : ℂ) * ⟪v i, v j⟫_ℂ := by
    have hself :
        ((‖∑ i ∈ F, (ω i : ℂ) • v i‖ ^ 2 : ℝ) : ℂ) =
          ⟪∑ i ∈ F, (ω i : ℂ) • v i, ∑ j ∈ F, (ω j : ℂ) • v j⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hself, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hint_ij (i j : ι) :
      Integrable (fun ω : ι → ℝ ↦ ((ω i * ω j : ℝ) : ℂ) * ⟪v i, v j⟫_ℂ)
        (stdGaussianProduct ι) := by
    have h1 : Integrable (fun ω : ι → ℝ ↦ ((ω i * ω j : ℝ) : ℂ)) (stdGaussianProduct ι) :=
      Complex.ofRealCLM.integrable_comp (integrable_coord_mul_stdGaussianProduct i j)
    simpa [mul_comm] using h1.mul_const ⟪v i, v j⟫_ℂ
  have hint_ij' (i j : ι) :
      Integrable (fun ω : ι → ℝ ↦ (ω i : ℂ) * (ω j : ℂ) * ⟪v i, v j⟫_ℂ)
        (stdGaussianProduct ι) := by
    simpa only [Complex.ofReal_mul] using hint_ij i j
  have hint_sum :
      Integrable (fun ω : ι → ℝ ↦ ∑ i ∈ F, ∑ j ∈ F, ((ω i * ω j : ℝ) : ℂ) * ⟪v i, v j⟫_ℂ)
        (stdGaussianProduct ι) :=
    MeasureTheory.integrable_finsetSum F fun i _ ↦
      MeasureTheory.integrable_finsetSum F fun j _ ↦ hint_ij i j
  have hcomplex :
      (∫ ω : ι → ℝ, ((‖∑ i ∈ F, (ω i : ℂ) • v i‖ ^ 2 : ℝ) : ℂ) ∂stdGaussianProduct ι) =
        ((∑ i ∈ F, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hpoint]
    rw [MeasureTheory.integral_finsetSum F fun i _ ↦
      MeasureTheory.integrable_finsetSum F fun j _ ↦ hint_ij i j]
    push_cast
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [MeasureTheory.integral_finsetSum F fun j _ ↦ hint_ij' i j]
    have hterm (j : ι) :
        (∫ ω : ι → ℝ, (ω i : ℂ) * (ω j : ℂ) * ⟪v i, v j⟫_ℂ ∂stdGaussianProduct ι) =
          if i = j then ((‖v i‖ : ℂ) ^ 2) else 0 := by
      simp_rw [← Complex.ofReal_mul]
      rw [integral_mul_const]
      have hre_int :
          (∫ ω : ι → ℝ, ((ω i * ω j : ℝ) : ℂ) ∂stdGaussianProduct ι) =
            ((∫ ω : ι → ℝ, ω i * ω j ∂stdGaussianProduct ι : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm (integrable_coord_mul_stdGaussianProduct i j)
      rw [hre_int, integral_coord_mul_stdGaussianProduct i j]
      split_ifs with hij
      · subst hij
        simp [inner_self_eq_norm_sq_to_K]
      · simp
    simp only [hterm, Finset.sum_ite_eq, hi, ↓reduceIte]
  have hre := congrArg Complex.re hcomplex
  have hcomm :
      (∫ ω : ι → ℝ, ((‖∑ i ∈ F, (ω i : ℂ) • v i‖ ^ 2 : ℝ) : ℂ) ∂stdGaussianProduct ι).re =
        ∫ ω : ι → ℝ, ‖∑ i ∈ F, (ω i : ℂ) • v i‖ ^ 2 ∂stdGaussianProduct ι := by
    have hint_real : Integrable (fun ω : ι → ℝ ↦ ((‖∑ i ∈ F, (ω i : ℂ) • v i‖ ^ 2 : ℝ) : ℂ))
        (stdGaussianProduct ι) := by
      simpa only [hpoint] using hint_sum
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_real]
    rfl
  rw [← hcomm, hre, Complex.ofReal_re]

/-- Cross-covariance of finite Gaussian sums:
`𝔼[⟨a, ∑_{i ∈ F} Z_i u_i⟩ ⟨∑_{j ∈ F} Z_j v_j, b⟩] = ∑_{i ∈ F} ⟨a, u_i⟩ ⟨v_i, b⟩`. -/
theorem integral_inner_finsetSum_coord {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : Finset ι) (u v : ι → E) (a b : E) :
    (∫ ω : ι → ℝ,
      ⟪a, ∑ i ∈ F, (ω i : ℂ) • u i⟫_ℂ * ⟪∑ j ∈ F, (ω j : ℂ) • v j, b⟫_ℂ
      ∂stdGaussianProduct ι) =
      ∑ i ∈ F, ⟪a, u i⟫_ℂ * ⟪v i, b⟫_ℂ := by
  classical
  have hpoint (ω : ι → ℝ) :
      ⟪a, ∑ i ∈ F, (ω i : ℂ) • u i⟫_ℂ * ⟪∑ j ∈ F, (ω j : ℂ) • v j, b⟫_ℂ =
        ∑ i ∈ F, ∑ j ∈ F, ((ω i * ω j : ℝ) : ℂ) * (⟪a, u i⟫_ℂ * ⟪v j, b⟫_ℂ) := by
    rw [inner_sum, sum_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [inner_smul_right, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hint_ij (i j : ι) :
      Integrable (fun ω : ι → ℝ ↦ ((ω i * ω j : ℝ) : ℂ) * (⟪a, u i⟫_ℂ * ⟪v j, b⟫_ℂ))
        (stdGaussianProduct ι) := by
    have h1 : Integrable (fun ω : ι → ℝ ↦ ((ω i * ω j : ℝ) : ℂ)) (stdGaussianProduct ι) :=
      Complex.ofRealCLM.integrable_comp (integrable_coord_mul_stdGaussianProduct i j)
    simpa [mul_comm] using h1.mul_const (⟪a, u i⟫_ℂ * ⟪v j, b⟫_ℂ)
  simp_rw [hpoint]
  rw [MeasureTheory.integral_finsetSum F fun i _ ↦
    MeasureTheory.integrable_finsetSum F fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [MeasureTheory.integral_finsetSum F fun j _ ↦ hint_ij i j]
  have hterm (j : ι) :
      (∫ ω : ι → ℝ, ((ω i * ω j : ℝ) : ℂ) * (⟪a, u i⟫_ℂ * ⟪v j, b⟫_ℂ)
        ∂stdGaussianProduct ι) = if i = j then ⟪a, u i⟫_ℂ * ⟪v i, b⟫_ℂ else 0 := by
    rw [integral_mul_const]
    have hre_int :
        (∫ ω : ι → ℝ, ((ω i * ω j : ℝ) : ℂ) ∂stdGaussianProduct ι) =
          ((∫ ω : ι → ℝ, ω i * ω j ∂stdGaussianProduct ι : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (integrable_coord_mul_stdGaussianProduct i j)
    rw [hre_int, integral_coord_mul_stdGaussianProduct i j]
    split_ifs with hij
    · subst hij
      simp
    · simp
  simp only [hterm, Finset.sum_ite_eq, hi, ↓reduceIte]

/-- Finite Gaussian sums `ω ↦ ∑ i ∈ F, (ω i : ℂ) • v i` belong to `L^2(stdGaussianProduct ι; E)`. -/
theorem memLp_finsetSum_coord {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : Finset ι) (v : ι → E) :
    MemLp (fun ω : ι → ℝ ↦ ∑ i ∈ F, (ω i : ℂ) • v i) 2 (stdGaussianProduct ι) := by
  refine MeasureTheory.memLp_finsetSum F fun i _ ↦ ?_
  have hcoord : MemLp (fun ω : ι → ℝ ↦ ω i) 2 (stdGaussianProduct ι) :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval_stdGaussianProduct i)
  exact (ContinuousLinearMap.toSpanSingleton ℂ (v i)).comp_memLp'
    (Complex.ofRealCLM.comp_memLp' hcoord)

/-- Every finite real linear combination `ω ↦ ∑ i ∈ F, c i * ω i` of standard normal coordinates
has a Gaussian law under `stdGaussianProduct ι`. -/
theorem hasGaussianLaw_finsetSum_real_coord {ι : Type*} (F : Finset ι) (c : ι → ℝ) :
    HasGaussianLaw (fun ω : ι → ℝ ↦ ∑ i ∈ F, c i * ω i) (stdGaussianProduct ι) := by
  classical
  have hmain : ∀ S : Finset ι,
      ∃ (v : ℝ≥0),
        (stdGaussianProduct ι).map (fun ω : ι → ℝ ↦ ∑ i ∈ S, c i * ω i) = gaussianReal 0 v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_⟩
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      rw [Measure.map_const]
      simp
    | @insert i S hi ih =>
      obtain ⟨vS, hvS⟩ := ih
      let vi : ℝ≥0 := ⟨c i ^ 2, sq_nonneg _⟩
      refine ⟨vi + vS, ?_⟩
      have hrew : (fun ω : ι → ℝ ↦ ∑ j ∈ insert i S, c j * ω j) =
          (fun ω : ι → ℝ ↦ c i * ω i) + (fun ω : ι → ℝ ↦ ∑ j ∈ S, c j * ω j) := by
        ext ω
        simp [Finset.sum_insert hi]
      rw [hrew]
      have hind_coord :
          (fun ω : ι → ℝ ↦ ω i) ⟂ᵢ[stdGaussianProduct ι]
            (fun ω : ι → ℝ ↦ ∑ j ∈ S, c j * ω j) := by
        let T : Finset ι := insert i S
        have hmp := measurePreserving_restrict_stdGaussianProduct T
        have hind_T : iIndepFun (fun idx : T ↦ fun y : T → ℝ ↦ y idx)
            (Measure.pi (fun _ : T ↦ gaussianReal 0 1)) :=
          iIndepFun_pi fun _ ↦ aemeasurable_id
        let A : Finset T := {⟨i, Finset.mem_insert_self i S⟩}
        let B : Finset T := S.attach.image fun j ↦ ⟨j.1, Finset.mem_insert_of_mem j.2⟩
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro x hxA hxB
          simp only [A, Finset.mem_singleton] at hxA
          simp only [B, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hxB
          obtain ⟨j, hjS, hjeq⟩ := hxB
          rw [hxA] at hjeq
          have hji : j = i := congrArg Subtype.val hjeq
          subst hji
          exact hi hjS
        have hind_AB :=
          hind_T.indepFun_finset A B hdisj (fun idx ↦ measurable_pi_apply idx)
        let φ₁ : (A → ℝ) → ℝ := fun z ↦ z ⟨⟨i, Finset.mem_insert_self i S⟩, by simp [A]⟩
        let φ₂ : (B → ℝ) → ℝ := fun z ↦
          ∑ j : S, c j.1 * z ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
            Finset.mem_image.2 ⟨j, Finset.mem_attach _ j, rfl⟩⟩
        have hind_φ :
            (φ₁ ∘ fun y : T → ℝ ↦ fun a : A ↦ y a.1) ⟂ᵢ[Measure.pi (fun _ : T ↦ gaussianReal 0 1)]
              (φ₂ ∘ fun y : T → ℝ ↦ fun b : B ↦ y b.1) :=
          hind_AB.comp (by fun_prop) (by fun_prop)
        rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind_φ ⊢
        intro U V hU hV
        have h1 := hind_φ U V hU hV
        have hpreU :
            (fun ω : ι → ℝ ↦ ω i) ⁻¹' U =
              T.restrict ⁻¹' ((φ₁ ∘ fun y : T → ℝ ↦ fun a : A ↦ y a.1) ⁻¹' U) := rfl
        have hpreV :
            (fun ω : ι → ℝ ↦ ∑ j ∈ S, c j * ω j) ⁻¹' V =
              T.restrict ⁻¹' ((φ₂ ∘ fun y : T → ℝ ↦ fun b : B ↦ y b.1) ⁻¹' V) := by
          ext ω
          simp [φ₂, T, Finset.sum_attach S fun j ↦ c j * ω j]
        rw [hpreU, hpreV, ← Set.preimage_inter,
          hmp.measure_preimage (hU.preimage (by fun_prop)).nullMeasurableSet,
          hmp.measure_preimage (hV.preimage (by fun_prop)).nullMeasurableSet,
          hmp.measure_preimage
            ((hU.preimage (by fun_prop)).inter (hV.preimage (by fun_prop))).nullMeasurableSet]
        exact h1
      have hind_scaled :
          (fun ω : ι → ℝ ↦ c i * ω i) ⟂ᵢ[stdGaussianProduct ι]
            (fun ω : ι → ℝ ↦ ∑ j ∈ S, c j * ω j) :=
        hind_coord.comp (measurable_const.mul measurable_id) measurable_id
      have hlaw_i : HasLaw (fun ω : ι → ℝ ↦ c i * ω i) (gaussianReal 0 vi)
          (stdGaussianProduct ι) := by
        have hbase : HasLaw (fun ω : ι → ℝ ↦ ω i) (gaussianReal 0 1) (stdGaussianProduct ι) :=
          ⟨(measurable_pi_apply i).aemeasurable,
            (measurePreserving_eval_stdGaussianProduct i).map_eq⟩
        have hmul := gaussianReal_const_mul hbase (c i)
        rw [mul_zero, mul_one] at hmul
        exact hmul
      have hS_meas : Measurable (fun ω : ι → ℝ ↦ ∑ j ∈ S, c j * ω j) :=
        Finset.measurable_sum S fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
      have hlaw_S : HasLaw (fun ω : ι → ℝ ↦ ∑ j ∈ S, c j * ω j) (gaussianReal 0 vS)
          (stdGaussianProduct ι) :=
        ⟨hS_meas.aemeasurable, hvS⟩
      have hadd := gaussianReal_add_gaussianReal_of_indepFun hind_scaled hlaw_i hlaw_S
      rw [add_zero] at hadd
      exact hadd
  obtain ⟨v, hv⟩ := hmain F
  have hF_meas : Measurable (fun ω : ι → ℝ ↦ ∑ i ∈ F, c i * ω i) :=
    Finset.measurable_sum F fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  exact ⟨hF_meas.aemeasurable, by rw [hv]; infer_instance⟩

end GaussianProductMeasure

end Papers.arxiv_2508_10321
