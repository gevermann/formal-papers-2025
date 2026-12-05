module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, Supratim Shit, "A Simple PTAS
   for Weighted $k$-means and Sensor Coverage", arXiv:2508.06460,
   https://arxiv.org/abs/2508.06460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.arxiv_2508_06460.Defs
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent Sampling and Null-Mixed Subsample Lemmas

This module proves the two foundational sampling lemmas from Akash Pareek and Supratim Shit,
*"A Simple PTAS for Weighted $k$-means and Sensor Coverage"* (`arXiv:2508.06460`), together with
their weighted generalizations used in the weighted $k$-means PTAS:

* **Lemma 2** (`lem:indepSampling`, Inaba et al. 1994, `main.tex:735-738`):
  * `pmfMean` and `pmfVariance`: expectation and squared-norm variance of a finite `PMF` mapped
    into an inner product space.
  * `pmf_sampleMean_markov`: general variance-via-Markov concentration for the unweighted
    arithmetic mean of `M` i.i.d. draws from any finite `PMF`.
  * `inaba_weighted_sampling`: weighted i.i.d. sampling from `(P, w)` (unweighted mean of `M`
    samples approximates `G(P)` within factor `1 + 1 / (δ * M)` with probability `≥ 1 - δ`).
  * `lemma_indepSampling`: exact unweighted specialization (`lem:indepSampling`).
* **Lemma 5** (`lem:prlemma`, `main.tex:920-929`):
  * `bernoulliPMF` and `nullMixPMF`: the experiment that draws from a distribution `q` with
    probability `γ` and returns `none` with probability `1 - γ`.
  * `pmf_nullMix_good_subtuple`: general Chernoff + Inaba sub-tuple guarantee using
    `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` and `Cslib.Probability.PMF.pi_bind`.
  * `lemma_prlemma`: exact unweighted statement of Lemma 5 (`main.tex:920-929`) with probability
    at least `3 / 4`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_06460

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF

section MarkovAndVariance

/-- Finite-space Markov inequality for a `PMF`: for `f ≥ 0` and `t > 0`,
`P(f > t) ≤ E[f] / t`. -/
theorem pmf_markov_gt {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 < t) :
    (μ.toOuterMeasure {a | t < f a}).toReal ≤ (∑ a : α, (μ a).toReal * f a) / t := by
  rw [toOuterMeasure_apply_toReal, le_div_iff₀ ht]
  calc
    (∑ a : α, if a ∈ {a | t < f a} then (μ a).toReal else 0) * t
        = ∑ a : α, (if t < f a then (μ a).toReal * t else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases h : t < f a <;> simp [h]
    _ ≤ ∑ a : α, (μ a).toReal * f a := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          by_cases h : t < f a
          · simp only [h, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left h.le ENNReal.toReal_nonneg
          · simp only [h, ↓reduceIte]
            exact mul_nonneg ENNReal.toReal_nonneg (hf a)

/-- Complementary form of Markov's inequality: `1 - E[f] / t ≤ P(f ≤ t)`. -/
theorem pmf_markov_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 < t) :
    1 - (∑ a : α, (μ a).toReal * f a) / t ≤ (μ.toOuterMeasure {a | f a ≤ t}).toReal := by
  have hcompl : {a : α | f a ≤ t} = {a : α | t < f a}ᶜ := by
    ext a
    simp [not_lt]
  have hadd := toOuterMeasure_toReal_add_compl μ {a | t < f a}
  have hgt := pmf_markov_gt μ f hf ht
  rw [hcompl]
  linarith

/-- Sum of real probability weights of a finite `PMF` equals `1`. -/
theorem pmf_sum_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have htsum : ∑ a : α, μ a = 1 := by
    simpa only [tsum_fintype] using μ.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top μ a), htsum, ENNReal.toReal_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expectation `∑ a, (q a).toReal • v a` of a vector-valued map under a finite `PMF`. -/
noncomputable def pmfMean {α : Type*} [Fintype α] (q : PMF α) (v : α → E) : E :=
  ∑ a : α, (q a).toReal • v a

/-- Squared-norm variance `∑ a, (q a).toReal * ‖v a - pmfMean q v‖²` of a vector-valued map under
a finite `PMF`. -/
noncomputable def pmfVariance {α : Type*} [Fintype α] (q : PMF α) (v : α → E) : ℝ :=
  ∑ a : α, (q a).toReal * ‖v a - pmfMean q v‖ ^ 2

/-- Sum formula for `pmfMean`. -/
theorem pmfMean_eq_sum {α : Type*} [Fintype α] (q : PMF α) (v : α → E) :
    pmfMean q v = ∑ a : α, (q a).toReal • v a := by
  rfl

/-- Sum formula for `pmfVariance`. -/
theorem pmfVariance_eq_sum {α : Type*} [Fintype α] (q : PMF α) (v : α → E) :
    pmfVariance q v = ∑ a : α, (q a).toReal * ‖v a - pmfMean q v‖ ^ 2 := by
  rfl

/-- `pmfVariance` is nonnegative. -/
theorem pmfVariance_nonneg {α : Type*} [Fintype α] (q : PMF α) (v : α → E) :
    0 ≤ pmfVariance q v :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- For distinct coordinates `j ≠ l` of a product `PMF`, the expectation of an inner product
`⟪f (S j), g (S l)⟫` factors into the inner product of the coordinate expectations. -/
private theorem sum_pi_mul_inner_of_ne {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : PMF α) (f g : α → E) {j l : ι} (hjl : j ≠ l) :
    ∑ S : ι → α, (pi (fun _ : ι ↦ q) S).toReal * ⟪f (S j), g (S l)⟫ =
      ⟪∑ a : α, (q a).toReal • f a, ∑ b : α, (q b).toReal • g b⟫ := by
  let p : ι → PMF α := fun _ ↦ q
  rw [← pi_bind_update p j, sum_bind_mul]
  have hinner : ∀ a : α,
      ∑ S : ι → α, (pi (Function.update p j (PMF.pure a)) S).toReal * ⟪f (S j), g (S l)⟫ =
        ⟪f a, ∑ b : α, (q b).toReal • g b⟫ := fun a ↦ by
    have hcongr :
        ∑ S : ι → α, (pi (Function.update p j (PMF.pure a)) S).toReal * ⟪f (S j), g (S l)⟫ =
          ∑ S : ι → α, (pi (Function.update p j (PMF.pure a)) S).toReal * ⟪f a, g (S l)⟫ := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hSj : S j = a
      · rw [hSj]
      · have hzero : pi (Function.update p j (PMF.pure a)) S = 0 := by
          rw [pi_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          simp [Function.update, hSj]
        simp [hzero]
    rw [hcongr]
    have heval := sum_pi_mul_eval (Function.update p j (PMF.pure a)) l (fun b ↦ ⟪f a, g b⟫)
    have hupd : Function.update p j (PMF.pure a) l = q := by
      simp [Function.update, hjl.symm, p]
    rw [heval, hupd, inner_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [real_inner_smul_right]
  simp_rw [hinner]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [real_inner_smul_left]

/-- Exact variance of the arithmetic mean of `M` i.i.d. draws from a finite `PMF` mapped into an
inner product space: `E[‖sampleMean (v ∘ S) - pmfMean q v‖²] = pmfVariance q v / M`. -/
theorem pmf_sampleMean_sq_expectation {α : Type*} [Fintype α] (q : PMF α) (v : α → E)
    {M : ℕ} (hM : 0 < M) :
    ∑ S : Fin M → α,
        (pi (fun _ : Fin M ↦ q) S).toReal *
          ‖sampleMean (fun j ↦ v (S j)) - pmfMean q v‖ ^ 2 =
      pmfVariance q v / M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hcenter : ∑ a : α, (q a).toReal • (v a - pmfMean q v) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, pmf_sum_toReal, one_smul]
    rw [← pmfMean_eq_sum, sub_self]
  have hmean : ∀ S : Fin M → α,
      sampleMean (fun j ↦ v (S j)) - pmfMean q v =
        (M : ℝ)⁻¹ • ∑ j : Fin M, (v (S j) - pmfMean q v) := fun S ↦ by
    rw [sampleMean_eq_smul_sum, Fintype.card_fin]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ M (pmfMean q v), smul_smul, inv_mul_cancel₀ hMne,
      one_smul]
  have hexpand : ∀ S : Fin M → α,
      ‖sampleMean (fun j ↦ v (S j)) - pmfMean q v‖ ^ 2 =
        ((M : ℝ) ^ 2)⁻¹ *
          ∑ j : Fin M, ∑ l : Fin M, ⟪v (S j) - pmfMean q v, v (S l) - pmfMean q v⟫ := fun S ↦ by
    rw [hmean S, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hMpos, mul_pow, inv_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _
  calc
    ∑ S : Fin M → α,
        (pi (fun _ : Fin M ↦ q) S).toReal * ‖sampleMean (fun j ↦ v (S j)) - pmfMean q v‖ ^ 2
        = ((M : ℝ) ^ 2)⁻¹ *
            ∑ j : Fin M, ∑ l : Fin M,
              ∑ S : Fin M → α,
                (pi (fun _ : Fin M ↦ q) S).toReal *
                  ⟪v (S j) - pmfMean q v, v (S l) - pmfMean q v⟫ := by
          simp_rw [hexpand, ← mul_assoc, mul_comm _ ((M : ℝ) ^ 2)⁻¹, mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
    _ = ((M : ℝ) ^ 2)⁻¹ * ∑ _j : Fin M, pmfVariance q v := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp_rw [real_inner_self_eq_norm_sq]
            rw [pmfVariance_eq_sum]
            exact sum_pi_mul_eval (fun _ : Fin M ↦ q) j (fun a ↦ ‖v a - pmfMean q v‖ ^ 2)
          · intro l _ hlj
            rw [sum_pi_mul_inner_of_ne q (fun a ↦ v a - pmfMean q v)
                (fun a ↦ v a - pmfMean q v) hlj.symm,
              hcenter, inner_zero_left]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
    _ = pmfVariance q v / M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hMne]

/-- General Markov concentration bound for the arithmetic mean of `M` i.i.d. draws from a finite
`PMF`: with probability at least `1 - δ`,
`‖sampleMean (v ∘ S) - pmfMean q v‖² ≤ pmfVariance q v / (δ * M)`. -/
theorem pmf_sampleMean_markov {α : Type*} [Fintype α] (q : PMF α) (v : α → E)
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤
      ((pi (fun _ : Fin M ↦ q)).toOuterMeasure
        {S : Fin M → α |
          ‖sampleMean (fun j ↦ v (S j)) - pmfMean q v‖ ^ 2 ≤
            pmfVariance q v / (δ * M)}).toReal := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hVnn : 0 ≤ pmfVariance q v := pmfVariance_nonneg q v
  rcases hVnn.eq_or_lt with hV0 | hVpos
  · have hE0 :
        ∑ S : Fin M → α,
          (pi (fun _ : Fin M ↦ q) S).toReal *
            ‖sampleMean (fun j ↦ v (S j)) - pmfMean q v‖ ^ 2 = 0 := by
      rw [pmf_sampleMean_sq_expectation q v hM, ← hV0, zero_div]
    have hsupp : ∀ S : Fin M → α, S ∈ (pi (fun _ : Fin M ↦ q)).support →
        ‖sampleMean (fun j ↦ v (S j)) - pmfMean q v‖ ^ 2 ≤ pmfVariance q v / (δ * M) := by
      intro S hS
      have hterm :
          (pi (fun _ : Fin M ↦ q) S).toReal *
            ‖sampleMean (fun j ↦ v (S j)) - pmfMean q v‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun T _ ↦
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).mp hE0 S (Finset.mem_univ S)
      have hppos : 0 < (pi (fun _ : Fin M ↦ q) S).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hS) (PMF.apply_ne_top _ _)
      have hnorm0 : ‖sampleMean (fun j ↦ v (S j)) - pmfMean q v‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hterm).resolve_left hppos.ne'
      rw [hnorm0, ← hV0, zero_div]
    have hprob1 :
        ((pi (fun _ : Fin M ↦ q)).toOuterMeasure
          {S : Fin M → α |
            ‖sampleMean (fun j ↦ v (S j)) - pmfMean q v‖ ^ 2 ≤
              pmfVariance q v / (δ * M)}).toReal = 1 := by
      rw [toOuterMeasure_apply_toReal, ← pmf_sum_toReal (pi (fun _ : Fin M ↦ q))]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : S ∈ (pi (fun _ : Fin M ↦ q)).support
      · simp [hsupp S hS]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hS, ENNReal.toReal_zero, ite_self]
    linarith
  · have ht : 0 < pmfVariance q v / (δ * M) := div_pos hVpos (mul_pos hδ hMpos)
    have hmarkov := pmf_markov_le (pi (fun _ : Fin M ↦ q))
      (fun S ↦ ‖sampleMean (fun j ↦ v (S j)) - pmfMean q v‖ ^ 2) (fun _ ↦ sq_nonneg _) ht
    rw [pmf_sampleMean_sq_expectation q v hM] at hmarkov
    have hratio : (pmfVariance q v / M) / (pmfVariance q v / (δ * M)) = δ := by
      field_simp [hVpos.ne', hMpos.ne', hδ.ne']
    rwa [hratio] at hmarkov

/-- Weighted generalization of **Lemma 2** (Inaba et al. 1994): drawing `M` i.i.d. points from
`(P, w)` proportionally to `w` and taking their *unweighted* arithmetic mean gives a
`(1 + 1 / (δ * M))`-approximation to the weighted 1-means cost with probability at least `1 - δ`. -/
theorem inaba_weighted_sampling {P : Finset E} {w : E → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w)
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤
      ((pi (fun _ : Fin M ↦ weightedInitPMF P w hw hW)).toOuterMeasure
        {S : Fin M → {p // p ∈ P} |
          weightedCostOne P w (sampleMean (fun j ↦ (S j : E))) ≤
            (1 + 1 / (δ * M)) * weightedCostOne P w (weightedCentroid P w)}).toReal := by
  let q := weightedInitPMF P w hw hW
  have hμ : pmfMean q (fun a : {p // p ∈ P} ↦ (a : E)) = weightedCentroid P w := by
    rw [pmfMean_eq_sum, weightedCentroid_eq_smul_sum, Finset.smul_sum]
    rw [← Finset.sum_coe_sort P (fun p ↦ (weightedWeight P w)⁻¹ • (w p • p))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [weightedInitPMF_apply_toReal, smul_smul, div_eq_inv_mul]
  have hV :
      pmfVariance q (fun a : {p // p ∈ P} ↦ (a : E)) =
        weightedCostOne P w (weightedCentroid P w) / weightedWeight P w := by
    rw [pmfVariance_eq_sum, hμ, weightedCostOne_eq_sum, Finset.sum_div,
      ← Finset.sum_coe_sort P (fun p ↦ w p * ‖p - weightedCentroid P w‖ ^ 2 / weightedWeight P w)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [weightedInitPMF_apply_toReal]
    ring
  have hbase := pmf_sampleMean_markov q (fun a : {p // p ∈ P} ↦ (a : E)) hM hδ
  refine hbase.trans (toOuterMeasure_toReal_mono _ fun S hS ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hS ⊢
  rw [hμ, hV] at hS
  rw [weightedCostOne_eq_centroid_add _ hW.ne']
  have hmul :
      weightedWeight P w * ‖sampleMean (fun j ↦ (S j : E)) - weightedCentroid P w‖ ^ 2 ≤
        1 / (δ * M) * weightedCostOne P w (weightedCentroid P w) := by
    calc
      weightedWeight P w * ‖sampleMean (fun j ↦ (S j : E)) - weightedCentroid P w‖ ^ 2
          ≤ weightedWeight P w *
              ((weightedCostOne P w (weightedCentroid P w) / weightedWeight P w) / (δ * M)) :=
            mul_le_mul_of_nonneg_left hS hW.le
      _ = 1 / (δ * M) * weightedCostOne P w (weightedCentroid P w) := by
            field_simp [hW.ne']
  linarith

/-- **Lemma 2** (`lem:indepSampling`, Inaba et al. 1994, `main.tex:735-738`): sampling `M` points
independently and uniformly with replacement from a nonempty unweighted point set `P` satisfies
`Δ(P, G(S)) ≤ (1 + 1 / (δ * M)) Δ(P, G(P))` with probability at least `1 - δ`. -/
theorem lemma_indepSampling {P : Finset E} (hP : P.Nonempty)
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    have : Nonempty {p // p ∈ P} := Finset.Nonempty.to_subtype hP
    1 - δ ≤
      ((uniformOfFintype (Fin M → {p // p ∈ P})).toOuterMeasure
        {S : Fin M → {p // p ∈ P} |
          unweightedCostOne P (sampleMean (fun j ↦ (S j : E))) ≤
            (1 + 1 / (δ * M)) * unweightedCostOne P (unweightedCentroid P)}).toReal := by
  have : Nonempty {p // p ∈ P} := Finset.Nonempty.to_subtype hP
  have hW : 0 < weightedWeight P (fun _ ↦ 1) := by
    rw [weightedWeight_one]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hP)
  have h := inaba_weighted_sampling (P := P) (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hW hM hδ
  have hpi :
      pi (fun _ : Fin M ↦ weightedInitPMF P (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hW) =
        uniformOfFintype (Fin M → {p // p ∈ P}) := by
    simp only [weightedInitPMF_unit_eq_uniform hP]
    exact pi_uniformOfFintype
  rw [hpi] at h
  simpa only [unweightedCostOne_eq_weightedCostOne,
    unweightedCentroid_eq_weightedCentroid hP] using h

end MarkovAndVariance

section NullMixedSampling

/-- Bernoulli `PMF` returning `true` with probability `γ` and `false` with probability `1 - γ`. -/
noncomputable def bernoulliPMF (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal γ else ENNReal.ofReal (1 - γ)) <| by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hγ0 (sub_nonneg.mpr hγ1), add_sub_cancel, ENNReal.ofReal_one]

/-- Real probability mass of `bernoulliPMF` on `true`. -/
theorem bernoulliPMF_true_toReal (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (bernoulliPMF γ hγ0 hγ1 true).toReal = γ := by
  simp only [bernoulliPMF, PMF.ofFintype_apply, ↓reduceIte]
  exact ENNReal.toReal_ofReal hγ0

/-- Real probability mass of `bernoulliPMF` on `false`. -/
theorem bernoulliPMF_false_toReal (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (bernoulliPMF γ hγ0 hγ1 false).toReal = 1 - γ := by
  simp only [bernoulliPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1)

/-- Null-mixed sampling experiment (`lem:prlemma`, `main.tex:921-925`): with probability `γ` sample
from `q` (returning `some a`), and with probability `1 - γ` return `none`. -/
noncomputable def nullMixPMF {α : Type*} (q : PMF α) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    PMF (Option α) :=
  (bernoulliPMF γ hγ0 hγ1).bind fun b ↦ if b then q.map some else PMF.pure none

/-- Probability mass of `nullMixPMF` on `some a`. -/
theorem nullMixPMF_some {α : Type*} (q : PMF α) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (a : α) :
    nullMixPMF q γ hγ0 hγ1 (some a) = ENNReal.ofReal γ * q a := by
  simp only [nullMixPMF, PMF.bind_apply, tsum_bool, ↓reduceIte, Bool.false_eq_true,
    PMF.pure_apply, Option.some_ne_none, mul_zero, zero_add, bernoulliPMF, PMF.ofFintype_apply,
    PMF.map_apply]
  congr 1
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [hx.symm]

/-- Probability mass of `nullMixPMF` on `none`. -/
theorem nullMixPMF_none {α : Type*} (q : PMF α) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    nullMixPMF q γ hγ0 hγ1 none = ENNReal.ofReal (1 - γ) := by
  simp only [nullMixPMF, PMF.bind_apply, tsum_bool, ↓reduceIte, Bool.false_eq_true,
    PMF.pure_apply, mul_one, bernoulliPMF, PMF.ofFintype_apply, PMF.map_apply,
    reduceCtorEq, tsum_zero, mul_zero, add_zero]

/-- Marginalizing a product `PMF` onto a coordinate embedding `idx : Fin M ↪ Fin ℓ` yields the
product of the selected coordinate `PMF`s. -/
private theorem pi_map_comp_embedding {α : Type*} [Finite α] {M ℓ : ℕ}
    (p : Fin ℓ → PMF α) (idx : Fin M ↪ Fin ℓ) :
    (pi p).map (fun ω j ↦ ω (idx j)) = pi (fun j ↦ p (idx j)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let S : Finset (Fin ℓ) := Finset.univ.map idx
  let eSplit : (Fin ℓ → α) ≃ ((Fin M → α) × (↥Sᶜ → α)) :=
    { toFun := fun ω ↦ (fun j ↦ ω (idx j), fun t ↦ ω t.1)
      invFun := fun z t ↦
        if ht : t ∈ S then
          z.1 (Finset.mem_map.mp ht).choose
        else
          z.2 ⟨t, Finset.mem_compl.mpr ht⟩
      left_inv := fun ω ↦ by
        funext t
        by_cases ht : t ∈ S
        · simp only [ht, ↓reduceDIte]
          exact congrArg ω (Finset.mem_map.mp ht).choose_spec.2
        · simp [ht]
      right_inv := fun ⟨y, r⟩ ↦ by
        ext j
        · have hj : idx j ∈ S := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
          simp only [hj, ↓reduceDIte]
          exact congrArg y (idx.injective (Finset.mem_map.mp hj).choose_spec.2)
        · have hj : j.1 ∉ S := Finset.mem_compl.mp j.2
          simp [hj] }
  ext y
  rw [PMF.map_apply, pi_apply, tsum_fintype]
  have hsplit : ∀ ω : Fin ℓ → α,
      pi p ω = (∏ j : Fin M, p (idx j) (ω (idx j))) * ∏ t : ↥Sᶜ, p t.1 (ω t.1) := fun ω ↦ by
    rw [pi_apply, ← Finset.prod_mul_prod_compl S (fun t ↦ p t (ω t))]
    congr 1
    · simp [S]
    · exact (Finset.prod_coe_sort Sᶜ (fun t ↦ p t (ω t))).symm
  have hcongr :
      (∑ b : Fin ℓ → α, @ite ENNReal (y = fun j ↦ b (idx j)) (Classical.propDecidable _)
          (pi p b) 0) =
        ∑ ω : Fin ℓ → α, if y = fun j ↦ ω (idx j) then pi p ω else 0 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : y = fun j ↦ ω (idx j) <;> simp [h]
  refine hcongr.trans ?_
  calc
    (∑ ω : Fin ℓ → α, if y = fun j ↦ ω (idx j) then pi p ω else 0)
        = ∑ z : (Fin M → α) × (↥Sᶜ → α),
            if y = z.1 then
              (∏ j : Fin M, p (idx j) (z.1 j)) * ∏ t : ↥Sᶜ, p t.1 (z.2 t)
            else 0 := by
          refine Fintype.sum_equiv eSplit _ _ fun ω ↦ ?_
          simp only [eSplit, Equiv.coe_fn_mk, hsplit ω]
    _ = ∑ r : ↥Sᶜ → α, (∏ j : Fin M, p (idx j) (y j)) * ∏ t : ↥Sᶜ, p t.1 (r t) := by
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'
            simp [hy'.symm]
          · intro hy
            exact absurd (Finset.mem_univ y) hy
    _ = (∏ j : Fin M, p (idx j) (y j)) * ∑ r : ↥Sᶜ → α, ∏ t : ↥Sᶜ, p t.1 (r t) := by
          rw [← Finset.mul_sum]
    _ = (∏ j : Fin M, p (idx j) (y j)) * ∏ t : ↥Sᶜ, ∑ a : α, p t.1 a := by
          congr 1
          exact (Fintype.prod_sum fun t : ↥Sᶜ ↦ fun a : α ↦ p t.1 a).symm
    _ = ∏ j : Fin M, p (idx j) (y j) := by
          have hone : ∀ t : ↥Sᶜ, ∑ a : α, p t.1 a = 1 := fun t ↦ by
            simpa only [tsum_fintype] using (p t.1).tsum_coe
          simp [hone]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General Chernoff + Inaba sub-tuple lemma for `ℓ` i.i.d. draws from `nullMixPMF q γ`:
if `M ≥ 5` and `4 * M ≤ ℓ * γ`, then with probability at least `3 / 4`, the `ℓ`-tuple contains
`M` non-null entries whose arithmetic mean satisfies
`‖sampleMean (v ∘ U) - pmfMean q v‖² ≤ 5 * pmfVariance q v / M`. -/
theorem pmf_nullMix_good_subtuple {α : Type*} [Fintype α] (q : PMF α) (v : α → E)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {M ℓ : ℕ} (hM5 : 5 ≤ M) (hℓ : (4 : ℝ) * M ≤ (ℓ : ℝ) * γ) :
    (3 / 4 : ℝ) ≤
      ((pi (fun _ : Fin ℓ ↦ nullMixPMF q γ hγ0 hγ1)).toOuterMeasure
        {ω : Fin ℓ → Option α |
          ∃ (idx : Fin M ↪ Fin ℓ) (U : Fin M → α),
            (∀ j : Fin M, ω (idx j) = some (U j)) ∧
            ‖sampleMean (fun j ↦ v (U j)) - pmfMean q v‖ ^ 2 ≤
              5 * pmfVariance q v / M}).toReal := by
  classical
  have hMpos : 0 < M := by omega
  let Good : Set (Fin ℓ → Option α) :=
    {ω | ∃ (idx : Fin M ↪ Fin ℓ) (U : Fin M → α),
      (∀ j : Fin M, ω (idx j) = some (U j)) ∧
      ‖sampleMean (fun j ↦ v (U j)) - pmfMean q v‖ ^ 2 ≤ 5 * pmfVariance q v / M}
  let pB : PMF (Fin ℓ → Bool) := pi (fun _ : Fin ℓ ↦ bernoulliPMF γ hγ0 hγ1)
  let kernel (B : Fin ℓ → Bool) : PMF (Fin ℓ → Option α) :=
    pi (fun t : Fin ℓ ↦ if B t then q.map some else PMF.pure none)
  have hdecomp : pi (fun _ : Fin ℓ ↦ nullMixPMF q γ hγ0 hγ1) = pB.bind kernel :=
    pi_bind (fun _ : Fin ℓ ↦ bernoulliPMF γ hγ0 hγ1)
      (fun _ b ↦ if b then q.map some else PMF.pure none)
  -- Step 1: Chernoff lower tail on the count of non-null trials.
  let score : Fin ℓ → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hscore : ∀ (t : Fin ℓ) (b : Bool), b ∈ (bernoulliPMF γ hγ0 hγ1).support →
      score t b ∈ Set.Icc (0 : ℝ) 1 := fun _ b _ ↦ by
    cases b <;> simp [score]
  have hmean : (4 : ℝ) * M ≤
      ∑ t : Fin ℓ, ∑ b : Bool, (bernoulliPMF γ hγ0 hγ1 b).toReal * score t b := by
    simp only [Fintype.sum_bool, score, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
      add_zero, bernoulliPMF_true_toReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact hℓ
  have hchernoff :=
    pi_sum_le_one_sub_mul (fun _ : Fin ℓ ↦ bernoulliPMF γ hγ0 hγ1) score hscore hmean
      (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  have hexp : Real.exp (-((3 / 4 : ℝ) ^ 2 * ((4 : ℝ) * M) / 2)) ≤ 1 / 20 := by
    have hM5r : (5 : ℝ) ≤ M := by exact_mod_cast hM5
    have hexp5 : (20 : ℝ) ≤ Real.exp 5 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h32 : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
      rw [← Real.exp_nat_mul] at h32
      norm_num at h32
      linarith
    have hle5 : (5 : ℝ) ≤ (3 / 4 : ℝ) ^ 2 * ((4 : ℝ) * M) / 2 := by nlinarith
    have hinv : Real.exp (-((3 / 4 : ℝ) ^ 2 * ((4 : ℝ) * M) / 2)) ≤ Real.exp (-5) :=
      Real.exp_le_exp.mpr (by linarith)
    have hinv5 : Real.exp (-5) ≤ 1 / 20 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp5
    exact hinv.trans hinv5
  let GoodMask : Set (Fin ℓ → Bool) :=
    {B | M ≤ (Finset.univ.filter fun t : Fin ℓ ↦ B t = true).card}
  have hbad_sub : GoodMaskᶜ ⊆
      {B : Fin ℓ → Bool | ∑ t : Fin ℓ, score t (B t) ≤ (1 - 3 / 4) * ((4 : ℝ) * M)} := by
    intro B hB
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, GoodMask, not_le] at hB ⊢
    have hsum_eq : (∑ t : Fin ℓ, score t (B t)) =
        ((Finset.univ.filter fun t : Fin ℓ ↦ B t = true).card : ℝ) := by
      simp [score, Finset.sum_boole]
    rw [hsum_eq]
    have hlt : ((Finset.univ.filter fun t : Fin ℓ ↦ B t = true).card : ℝ) < (M : ℝ) :=
      Nat.cast_lt.mpr hB
    linarith
  have hgoodMask_prob : (19 / 20 : ℝ) ≤ (pB.toOuterMeasure GoodMask).toReal := by
    have hbad : (pB.toOuterMeasure GoodMaskᶜ).toReal ≤ 1 / 20 :=
      (toOuterMeasure_toReal_mono pB hbad_sub).trans (hchernoff.trans hexp)
    have hadd := toOuterMeasure_toReal_add_compl pB GoodMask
    linarith
  -- Step 2: Conditioned on any good mask `B`, the first `M` active trials yield an i.i.d. sample.
  have hcond : ∀ B ∈ GoodMask, (4 / 5 : ℝ) ≤ ((kernel B).toOuterMeasure Good).toReal := by
    intro B hB
    let S : Finset (Fin ℓ) := Finset.univ.filter fun t : Fin ℓ ↦ B t = true
    have hScard : M ≤ S.card := hB
    let idx : Fin M ↪ Fin ℓ :=
      (Fin.castLEEmb hScard).trans (S.orderEmbOfFin rfl).toEmbedding
    have hidx_true : ∀ j : Fin M, B (idx j) = true := fun j ↦ by
      have hmem : idx j ∈ S := Finset.orderEmbOfFin_mem S rfl (Fin.castLE hScard j)
      exact (Finset.mem_filter.mp hmem).2
    have hpush :
        (kernel B).map (fun ω j ↦ ω (idx j)) =
          (pi (fun _ : Fin M ↦ q)).map (fun U j ↦ some (U j)) := by
      rw [pi_map_comp_embedding]
      have hfun : (fun j : Fin M ↦ if B (idx j) then q.map some else PMF.pure none) =
          (fun _ : Fin M ↦ q.map some) := by
        funext j
        simp [hidx_true j]
      rw [hfun]
      exact pi_map (fun _ : Fin M ↦ q) (fun _ ↦ some)
    let GoodU : Set (Fin M → α) :=
      {U | ‖sampleMean (fun j ↦ v (U j)) - pmfMean q v‖ ^ 2 ≤ 5 * pmfVariance q v / M}
    have hinaba : (4 / 5 : ℝ) ≤ ((pi (fun _ : Fin M ↦ q)).toOuterMeasure GoodU).toReal := by
      have h := pmf_sampleMean_markov q v hMpos (show (0 : ℝ) < 1 / 5 by norm_num)
      have hsimp : pmfVariance q v / ((1 / 5 : ℝ) * M) = 5 * pmfVariance q v / M := by ring
      rw [hsimp] at h
      linarith
    have hle :
        ((pi (fun _ : Fin M ↦ q)).toOuterMeasure GoodU).toReal ≤
          ((kernel B).toOuterMeasure Good).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
      let target : Set (Fin M → Option α) := {y | ∃ U ∈ GoodU, y = fun j ↦ some (U j)}
      have h1 :
          ∑ U : Fin M → α, (if U ∈ GoodU then (pi (fun _ : Fin M ↦ q) U).toReal else 0) =
            ∑ y : Fin M → Option α,
              ((pi (fun _ : Fin M ↦ q)).map (fun U j ↦ some (U j)) y).toReal *
                (if y ∈ target then 1 else 0) := by
        rw [sum_map_mul]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        have hmem : (fun j ↦ some (U j)) ∈ target ↔ U ∈ GoodU := by
          constructor
          · rintro ⟨U', hU', heq⟩
            have : U' = U := funext fun j ↦ Option.some.inj (congrFun heq j).symm
            rwa [← this]
          · intro hU
            exact ⟨U, hU, rfl⟩
        by_cases hU : U ∈ GoodU <;> simp [hmem, hU]
      rw [h1, ← hpush, sum_map_mul]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases ht : (fun j ↦ ω (idx j)) ∈ target
      · obtain ⟨U, hU, heq⟩ := ht
        have hωGood : ω ∈ Good :=
          ⟨idx, U, fun j ↦ congrFun heq j, hU⟩
        simp [hωGood, show (fun j ↦ ω (idx j)) ∈ target from ⟨U, hU, heq⟩]
      · simp only [ht, ↓reduceIte, mul_zero]
        split_ifs
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
    exact hinaba.trans hle
  -- Step 3: Combine via the law of total probability.
  rw [hdecomp, toOuterMeasure_toReal_eq_sum_ite, sum_bind_mul]
  calc
    (3 / 4 : ℝ) ≤ (19 / 20) * (4 / 5) := by norm_num
    _ ≤ (pB.toOuterMeasure GoodMask).toReal * (4 / 5) :=
          mul_le_mul_of_nonneg_right hgoodMask_prob (by norm_num)
    _ = ∑ B : Fin ℓ → Bool, (if B ∈ GoodMask then (pB B).toReal * (4 / 5) else 0) := by
          rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          split_ifs <;> ring
    _ ≤ ∑ B : Fin ℓ → Bool, (pB B).toReal * ((kernel B).toOuterMeasure Good).toReal := by
          refine Finset.sum_le_sum fun B _ ↦ ?_
          by_cases hB : B ∈ GoodMask
          · simp only [hB, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (hcond B hB) ENNReal.toReal_nonneg
          · simp only [hB, ↓reduceIte]
            exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = ∑ B : Fin ℓ → Bool, (pB B).toReal *
          ∑ ω : Fin ℓ → Option α, (kernel B ω).toReal * (if ω ∈ Good then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [toOuterMeasure_toReal_eq_sum_ite]

/-- **Lemma 5** (`lem:prlemma`, `main.tex:920-929`): repeating the null-mixed uniform sampling
experiment on a nonempty unweighted point set `P'` for `ℓ` trials (with `ℓ * γ ≥ 400 / ε` and
`M ≥ 100 / ε`, `4 * M ≤ ℓ * γ`, `0 < ε ≤ 1`) produces with probability at least `3 / 4` a
sub-multiset `U` of size `M` whose unweighted centroid satisfies
`Δ(P', G(U)) ≤ (1 + ε / 20) Δ(P', G(P'))`. -/
theorem lemma_prlemma {P' : Finset E} (hP' : P'.Nonempty)
    {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {M ℓ : ℕ} (hM : 100 / ε ≤ (M : ℝ)) (hℓ : (4 : ℝ) * M ≤ (ℓ : ℝ) * γ) :
    have : Nonempty {p // p ∈ P'} := Finset.Nonempty.to_subtype hP'
    (3 / 4 : ℝ) ≤
      ((pi (fun _ : Fin ℓ ↦
          nullMixPMF (uniformOfFintype {p // p ∈ P'}) γ hγ0.le hγ1)).toOuterMeasure
        {ω : Fin ℓ → Option {p // p ∈ P'} |
          ∃ (idx : Fin M ↪ Fin ℓ) (U : Fin M → {p // p ∈ P'}),
            (∀ j : Fin M, ω (idx j) = some (U j)) ∧
            unweightedCostOne P' (sampleMean (fun j ↦ (U j : E))) ≤
              (1 + ε / 20) * unweightedCostOne P' (unweightedCentroid P')}).toReal := by
  have : Nonempty {p // p ∈ P'} := Finset.Nonempty.to_subtype hP'
  have hM5 : 5 ≤ M := by
    have : (100 : ℝ) ≤ M := by
      calc
        (100 : ℝ) = 100 / 1 := by norm_num
        _ ≤ 100 / ε := div_le_div_of_nonneg_left (by norm_num) hε0 hε1
        _ ≤ M := hM
    exact_mod_cast (by linarith : (5 : ℝ) ≤ M)
  have hW : 0 < weightedWeight P' (fun _ ↦ 1) := by
    rw [weightedWeight_one]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hP')
  let q := uniformOfFintype {p // p ∈ P'}
  have hq : q = weightedInitPMF P' (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hW :=
    (weightedInitPMF_unit_eq_uniform hP').symm
  have hμ : pmfMean q (fun a : {p // p ∈ P'} ↦ (a : E)) = unweightedCentroid P' := by
    rw [pmfMean_eq_sum, hq, unweightedCentroid_eq_weightedCentroid hP',
      weightedCentroid_eq_smul_sum, Finset.smul_sum]
    rw [← Finset.sum_coe_sort P' (fun p ↦ (weightedWeight P' (fun _ ↦ 1))⁻¹ • ((1 : ℝ) • p))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [weightedInitPMF_apply_toReal, smul_smul, div_eq_inv_mul]
  have hV :
      pmfVariance q (fun a : {p // p ∈ P'} ↦ (a : E)) =
        unweightedCostOne P' (unweightedCentroid P') / (P'.card : ℝ) := by
    rw [pmfVariance_eq_sum, hμ, hq, unweightedCostOne_eq_weightedCostOne, weightedCostOne_eq_sum,
      Finset.sum_div, ← Finset.sum_coe_sort P'
        (fun p ↦ (1 : ℝ) * ‖p - unweightedCentroid P'‖ ^ 2 / (P'.card : ℝ))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [weightedInitPMF_apply_toReal, weightedWeight_one]
    ring
  have hbase := pmf_nullMix_good_subtuple q (fun a : {p // p ∈ P'} ↦ (a : E)) hγ0.le hγ1 hM5 hℓ
  refine hbase.trans (toOuterMeasure_toReal_mono _ fun ω hω ↦ ?_)
  obtain ⟨idx, U, hUeq, hUbound⟩ := hω
  refine ⟨idx, U, hUeq, ?_⟩
  rw [hμ, hV] at hUbound
  rw [unweightedCostOne_eq_centroid_add hP']
  have hcardpos : (0 : ℝ) < P'.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hP')
  have hcostnn : 0 ≤ unweightedCostOne P' (unweightedCentroid P') := by
    rw [unweightedCostOne_eq_weightedCostOne]
    exact weightedCostOne_nonneg (fun _ _ ↦ zero_le_one) _
  have h5M : (5 : ℝ) / M ≤ ε / 20 := by
    have hMpos : (0 : ℝ) < M := by positivity
    rw [div_le_div_iff₀ hMpos (by norm_num)]
    have := (div_le_iff₀ hε0).mp hM
    nlinarith
  have hmul :
      (P'.card : ℝ) * ‖sampleMean (fun j ↦ (U j : E)) - unweightedCentroid P'‖ ^ 2 ≤
        (ε / 20) * unweightedCostOne P' (unweightedCentroid P') := by
    calc
      (P'.card : ℝ) * ‖sampleMean (fun j ↦ (U j : E)) - unweightedCentroid P'‖ ^ 2
          ≤ (P'.card : ℝ) *
              (5 * (unweightedCostOne P' (unweightedCentroid P') / P'.card) / M) :=
            mul_le_mul_of_nonneg_left hUbound hcardpos.le
      _ = (5 / M) * unweightedCostOne P' (unweightedCentroid P') := by
            field_simp [hcardpos.ne']
      _ ≤ (ε / 20) * unweightedCostOne P' (unweightedCentroid P') :=
            mul_le_mul_of_nonneg_right h5M hcostnn
  linarith

end NullMixedSampling

end Papers.arxiv_2508_06460
