module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.ExpConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Martingale Difference Decomposition for Bulk Weibull Matching Costs

Splicing symmetries, conditional expectation characterization, martingale difference representation,
and variance decomposition for the bulk Weibull$(d)$ matching cost $W_{n,2}$ under standard Lean
axioms (`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.bulkCondExp_zero`,
  `Papers.arxiv_2510_22701.bulkCondExp_of_ge`,
  `Papers.arxiv_2510_22701.sum_martingaleDiff_eq`,
  `Papers.arxiv_2510_22701.martingaleDiff_eq_integral_sub`: endpoint evaluations, telescoping
  decomposition $W_{n,2} - \mathbb{E} W_{n,2} = \sum_{k=1}^{m_n} \widehat{\Delta}_{n,k}$, and
  resampling integral identity (equation (3.7)).
* `Papers.arxiv_2510_22701.stronglyMeasurable_comap_expPrefix_bulkCondExp`,
  `Papers.arxiv_2510_22701.stronglyMeasurable_comap_expPrefix_martingaleDiff`,
  `Papers.arxiv_2510_22701.condExp_comap_expPrefix_bulkCost_ae_eq`,
  `Papers.arxiv_2510_22701.condExp_comap_expPrefix_martingaleDiff_ae_eq_zero`,
  `Papers.arxiv_2510_22701.memLp_two_martingaleDiff`,
  `Papers.arxiv_2510_22701.integrable_martingaleDiff`,
  `Papers.arxiv_2510_22701.integral_martingaleDiff_mul_eq_zero`,
  `Papers.arxiv_2510_22701.variance_bulkCost_eq_sum_martingaleDiff_sq`: conditional expectation
  characterization, orthogonality, and variance identity (equation (3.8)).

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
* Section 3: martingale difference representation in equation (3.7) and variance decomposition
  in equation (3.8).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Splicing Symmetries, Conditional Expectations, and Variance Identities -/

/-- Measurability of the coordinate prefix projection `expPrefix k`. -/
theorem measurable_expPrefix {n : ℕ} (k : ℕ) :
    Measurable (expPrefix (n := n) k) := by
  refine Measurable.of_eval fun i : Fin n ↦ ?_
  by_cases hi : i.1 < k
  · have hfn : (fun ω : ExpResampleSample n ↦ expPrefix k ω i) =
        (fun x : ExpSample n ↦ x i) ∘ Prod.fst := by ext ω; simp [expPrefix_def, hi]
    rw [hfn]; exact (measurable_pi_apply i).comp measurable_fst
  · have hfn : (fun ω : ExpResampleSample n ↦ expPrefix k ω i) = fun _ ↦ 0 := by
      ext ω; simp [expPrefix_def, hi]
    rw [hfn]; exact measurable_const

private lemma comap_expPrefix_mono {n j k : ℕ} (hjk : j ≤ k) :
    MeasurableSpace.comap (expPrefix (n := n) j) inferInstance ≤
      MeasurableSpace.comap (expPrefix (n := n) k) inferInstance := by
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  let trunc : ExpSample n → ExpSample n := fun x i ↦ if i.1 < j then x i else 0
  have htrunc : Measurable trunc := Measurable.of_eval fun i : Fin n ↦ by
    by_cases hi : i.1 < j
    · have hfn : (fun x : ExpSample n ↦ trunc x i) = Function.eval i := by ext x; simp [trunc, hi]
      rw [hfn]; exact measurable_pi_apply i
    · have hfn : (fun x : ExpSample n ↦ trunc x i) = fun _ ↦ 0 := by ext x; simp [trunc, hi]
      rw [hfn]; exact measurable_const
  refine ⟨trunc ⁻¹' t, ht.preimage htrunc, ?_⟩
  ext ω; simp only [mem_preimage]
  have heq : trunc (expPrefix k ω) = expPrefix j ω := by
    ext i
    by_cases hi : i.1 < j
    · have hik : i.1 < k := lt_of_lt_of_le hi hjk
      simp [trunc, expPrefix_def, hi, hik]
    · simp [trunc, expPrefix_def, hi]
  rw [heq]

/-- Measurability of the coordinate splicing map `spliceExp k`. -/
theorem measurable_spliceExp {n : ℕ} (k : ℕ) :
    Measurable (fun p : ExpSample n × ExpSample n ↦ spliceExp k p.1 p.2) := by
  refine Measurable.of_eval fun i : Fin n ↦ ?_
  by_cases hi : i.1 < k
  · have hfn : (fun p : ExpSample n × ExpSample n ↦ spliceExp k p.1 p.2 i) =
        (fun x : ExpSample n ↦ x i) ∘ Prod.fst := by ext p; simp [hi]
    rw [hfn]; exact (measurable_pi_apply i).comp measurable_fst
  · have hfn : (fun p : ExpSample n × ExpSample n ↦ spliceExp k p.1 p.2 i) =
        (fun x : ExpSample n ↦ x i) ∘ Prod.snd := by ext p; simp [hi]
    rw [hfn]; exact (measurable_pi_apply i).comp measurable_snd

/-- Measurability of the bulk Weibull$(d)$ matching cost `bulkCost d α κ`. -/
theorem measurable_bulkCost {n : ℕ} (d α : ℝ) (κ : ℕ) :
    Measurable (bulkCost (n := n) d α κ) := by
  rw [show bulkCost (n := n) d α κ =
      fun ω ↦ ∑ i ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ), weibullMatchedCost d i ω
    from funext (bulkCost_def d α κ)]
  exact Finset.measurable_sum _ fun i _ ↦ measurable_weibullMatchedCost d i

/-- Measurability of the resampled bulk Weibull$(d)$ cost `bulkCostResampled d α κ k`. -/
theorem measurable_bulkCostResampled {n : ℕ} (d α : ℝ) (κ k : ℕ) :
    Measurable (bulkCostResampled (n := n) d α κ k) := by
  rw [show bulkCostResampled (n := n) d α κ k =
      fun ω ↦ ∑ i ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ),
        weibullMatchedCostResampled d k i ω
    from funext (bulkCostResampled_def d α κ k)]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  rw [show weibullMatchedCostResampled (n := n) d k i =
      fun ω ↦ (expMatchedCostResampled k i ω) ^ (1 / d)
    from funext (weibullMatchedCostResampled_def d k i)]
  exact (measurable_expMatchedCostResampled k i).pow_const (1 / d)

private lemma bulkCost_eq_of_fst_eq {n : ℕ} (d α : ℝ) (κ : ℕ) {ω₁ ω₂ : ExpResampleSample n}
    (h : ω₁.1 = ω₂.1) : bulkCost d α κ ω₁ = bulkCost d α κ ω₂ := by
  have hstep : ∀ i, expStep i ω₁ = expStep i ω₂ := fun i ↦ by rw [expStep_def, expStep_def, h]
  have hcost : ∀ j, expMatchedCost j ω₁ = expMatchedCost j ω₂ := fun j ↦ by
    rw [expMatchedCost_def, expMatchedCost_def]
    exact Finset.sum_congr rfl fun i _ ↦ hstep i
  rw [bulkCost_def, bulkCost_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weibullMatchedCost_def, weibullMatchedCost_def, hcost j]

/-- At index $k = 0$, the conditional expectation $\mathbb{E}[W_{n,2} \mid \mathcal{F}_0]$ reduces
to the unconditional expectation $\mathbb{E} W_{n,2}$. -/
theorem bulkCondExp_zero {n : ℕ} (d α : ℝ) (κ : ℕ) (ω : ExpResampleSample n) :
    bulkCondExp d α κ 0 ω = ∫ ω', bulkCost d α κ ω' ∂expResampleMeasure n := by
  rw [bulkCondExp_def]
  have hsp : ∀ z : ExpSample n, spliceExp 0 ω.1 z = z := fun z ↦ by ext i; simp
  simp_rw [hsp]
  let g : ExpSample n → ℝ := fun z ↦ bulkCost d α κ (z, z)
  have hg_meas : Measurable g :=
    (measurable_bulkCost d α κ).comp (measurable_id.prodMk measurable_id)
  have hmp : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]; exact measurePreserving_fst
  calc ∫ z, g z ∂expIncrementMeasure n
      = ∫ z, g z ∂(expResampleMeasure n).map Prod.fst := by rw [hmp.map_eq]
    _ = ∫ ω', g ω'.1 ∂expResampleMeasure n :=
        integral_map hmp.measurable.aemeasurable
          (hmp.map_eq.symm ▸ hg_meas.aestronglyMeasurable)
    _ = ∫ ω', bulkCost d α κ ω' ∂expResampleMeasure n :=
        integral_congr_ae (.of_forall fun _ ↦ bulkCost_eq_of_fst_eq d α κ rfl)

/-- For $k \ge m_n$, $\mathbb{E}[W_{n,2} \mid \mathcal{F}_k] = W_{n,2}$ identically because
$W_{n,2}$ depends only on $(X_1, \dots, X_{m_n})$. -/
theorem bulkCondExp_of_ge {n : ℕ} (d α : ℝ) (κ k : ℕ) (hk : bulkCutoff n κ ≤ k)
    (ω : ExpResampleSample n) :
    bulkCondExp d α κ k ω = bulkCost d α κ ω := by
  rw [bulkCondExp_def]
  have hconst : ∀ z : ExpSample n, bulkCost d α κ (spliceExp k ω.1 z, z) = bulkCost d α κ ω := by
    intro z; rw [bulkCost_def, bulkCost_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2.trans hk
    rw [weibullMatchedCost_def, weibullMatchedCost_def, expMatchedCost_def, expMatchedCost_def]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2.trans hjk
    rw [expStep_def, expStep_def]
    split_ifs with h_in
    · have hlt : (⟨i - 1, by omega⟩ : Fin n).1 < k := by simp; omega
      simp [hlt]
    · rfl
  simp_rw [hconst, integral_const, probReal_univ, one_smul]

/-- Martingale telescoping identity $W_{n,2} - \mathbb{E} W_{n,2} = \sum_{k=1}^{m_n}
\widehat{\Delta}_{n,k}$. -/
theorem sum_martingaleDiff_eq {n : ℕ} (d α : ℝ) (κ : ℕ) (ω : ExpResampleSample n) :
    ∑ k ∈ Finset.Icc 1 (bulkCutoff n κ), martingaleDiff d α κ k ω =
      bulkCost d α κ ω - ∫ ω', bulkCost d α κ ω' ∂expResampleMeasure n := by
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, martingaleDiff d α κ k ω =
      bulkCondExp d α κ m ω - bulkCondExp d α κ 0 ω := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih, martingaleDiff_def]
      simp only [Nat.add_sub_cancel]; ring
  rw [htel (bulkCutoff n κ), bulkCondExp_of_ge d α κ (bulkCutoff n κ) le_rfl ω,
    bulkCondExp_zero d α κ ω]

/-- Coupled splicing involution on `ExpResampleSample n × ExpResampleSample n` sending
`(ω, z)` to `((spliceExp k ω.1 z.1, z.2), (spliceExp k z.1 ω.1, ω.2))`. -/
def coupleSpliceSwap (n k : ℕ)
    (q : ExpResampleSample n × ExpResampleSample n) :
    ExpResampleSample n × ExpResampleSample n :=
  ((spliceExp k q.1.1 q.2.1, q.2.2), (spliceExp k q.2.1 q.1.1, q.1.2))

/-- Definitional equation for `coupleSpliceSwap`. -/
theorem coupleSpliceSwap_def (n k : ℕ)
    (q : ExpResampleSample n × ExpResampleSample n) :
    coupleSpliceSwap n k q =
      ((spliceExp k q.1.1 q.2.1, q.2.2), (spliceExp k q.2.1 q.1.1, q.1.2)) := by rfl

/-- First coordinate projection of `coupleSpliceSwap`. -/
theorem coupleSpliceSwap_fst (n k : ℕ)
    (q : ExpResampleSample n × ExpResampleSample n) :
    (coupleSpliceSwap n k q).1 = (spliceExp k q.1.1 q.2.1, q.2.2) := by rfl

/-- The coupled splicing involution `coupleSpliceSwap n k` preserves the product resampling
measure `(expResampleMeasure n).prod (expResampleMeasure n)`. -/
theorem measurePreserving_coupleSpliceSwap (n k : ℕ) :
    MeasurePreserving (coupleSpliceSwap n k)
      ((expResampleMeasure n).prod (expResampleMeasure n))
      ((expResampleMeasure n).prod (expResampleMeasure n)) := by
  let Idx := (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)
  let μ : Fin n → Measure ℝ := fun j ↦ expMeasure (((n - j.1 : ℝ)) ^ 2)
  have hprob : ∀ j : Fin n, IsProbabilityMeasure (μ j) := fun j ↦
    isProbabilityMeasure_expMeasure (by have := Nat.cast_lt (α := ℝ).mpr j.2; positivity)
  let μ2 : Fin n ⊕ Fin n → Measure ℝ := Sum.elim μ μ
  have hprob2 : ∀ s : Fin n ⊕ Fin n, IsProbabilityMeasure (μ2 s) := by
    rintro (j | j) <;> exact hprob j
  let μ4 : Idx → Measure ℝ := Sum.elim μ2 μ2
  have hprob4 : ∀ s : Idx, IsProbabilityMeasure (μ4 s) := by
    rintro (s | s) <;> exact hprob2 s
  let e2 : (Fin n ⊕ Fin n → ℝ) ≃ᵐ ExpResampleSample n :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)
  let e1 : (Idx → ℝ) ≃ᵐ (Fin n ⊕ Fin n → ℝ) × (Fin n ⊕ Fin n → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx ↦ ℝ)
  let e : (Idx → ℝ) ≃ᵐ ExpResampleSample n × ExpResampleSample n := e1.trans (e2.prodCongr e2)
  have hmp_e2 : MeasurePreserving e2 (Measure.pi μ2) (expResampleMeasure n) := by
    rw [expResampleMeasure_def, expIncrementMeasure_def]
    exact measurePreserving_sumPiEquivProdPi μ2
  have hmp_e1 : MeasurePreserving e1 (Measure.pi μ4) ((Measure.pi μ2).prod (Measure.pi μ2)) :=
    measurePreserving_sumPiEquivProdPi μ4
  have hmp_e : MeasurePreserving e (Measure.pi μ4)
      ((expResampleMeasure n).prod (expResampleMeasure n)) :=
    (hmp_e2.prod hmp_e2).comp hmp_e1
  have hmp_esymm : MeasurePreserving e.symm
      ((expResampleMeasure n).prod (expResampleMeasure n)) (Measure.pi μ4) := by
    have h1 : MeasurePreserving e1.symm ((Measure.pi μ2).prod (Measure.pi μ2)) (Measure.pi μ4) :=
      measurePreserving_sumPiEquivProdPi_symm μ4
    have h2 : MeasurePreserving e2.symm (expResampleMeasure n) (Measure.pi μ2) := by
      rw [expResampleMeasure_def, expIncrementMeasure_def]
      exact measurePreserving_sumPiEquivProdPi_symm μ2
    exact h1.comp (h2.prod h2)
  let τfun : Idx → Idx := fun s ↦ match s with
    | Sum.inl (Sum.inl i) => if i.1 < k then Sum.inl (Sum.inl i) else Sum.inr (Sum.inl i)
    | Sum.inl (Sum.inr i) => Sum.inr (Sum.inr i)
    | Sum.inr (Sum.inl i) => if i.1 < k then Sum.inr (Sum.inl i) else Sum.inl (Sum.inl i)
    | Sum.inr (Sum.inr i) => Sum.inl (Sum.inr i)
  have hτ_inv : Function.Involutive τfun := by
    rintro ((i | i) | (i | i)) <;> by_cases hi : i.1 < k <;> simp [τfun, hi]
  let τ : Idx ≃ Idx := hτ_inv.toPerm
  have hμτ : (fun s ↦ μ4 (τ s)) = μ4 := by
    funext s
    rcases s with ((i | i) | (i | i)) <;> by_cases hi : i.1 < k <;> simp [τ, τfun, hi, μ4, μ2]
  have hmp_τ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Idx ↦ ℝ) τ)
      (Measure.pi μ4) (Measure.pi μ4) := by
    have h := measurePreserving_piCongrLeft (α := fun _ : Idx ↦ ℝ) μ4 τ
    rwa [hμτ] at h
  have hcomp : coupleSpliceSwap n k =
      e ∘ (MeasurableEquiv.piCongrLeft (fun _ : Idx ↦ ℝ) τ) ∘ e.symm := by
    funext q
    have hll : ∀ i, e.symm q (Sum.inl (Sum.inl i)) = q.1.1 i := fun _ ↦ rfl
    have hlr : ∀ i, e.symm q (Sum.inl (Sum.inr i)) = q.1.2 i := fun _ ↦ rfl
    have hrl : ∀ i, e.symm q (Sum.inr (Sum.inl i)) = q.2.1 i := fun _ ↦ rfl
    have hrr : ∀ i, e.symm q (Sum.inr (Sum.inr i)) = q.2.2 i := fun _ ↦ rfl
    have he_ll : ∀ (f : Idx → ℝ) (i : Fin n), (e f).1.1 i = f (Sum.inl (Sum.inl i)) :=
      fun _ _ ↦ rfl
    have he_lr : ∀ (f : Idx → ℝ) (i : Fin n), (e f).1.2 i = f (Sum.inl (Sum.inr i)) :=
      fun _ _ ↦ rfl
    have he_rl : ∀ (f : Idx → ℝ) (i : Fin n), (e f).2.1 i = f (Sum.inr (Sum.inl i)) :=
      fun _ _ ↦ rfl
    have he_rr : ∀ (f : Idx → ℝ) (i : Fin n), (e f).2.2 i = f (Sum.inr (Sum.inr i)) :=
      fun _ _ ↦ rfl
    have heval : ∀ s : Idx,
        MeasurableEquiv.piCongrLeft (fun _ : Idx ↦ ℝ) τ (e.symm q) s =
          e.symm q (τ.symm s) := fun s ↦
      Equiv.piCongrLeft_apply_eq_cast (P := fun _ : Idx ↦ ℝ) (e := τ) (e.symm q) s
    apply Prod.ext <;> apply Prod.ext <;> funext i
    · simp only [coupleSpliceSwap, spliceExp_apply, Function.comp_apply, he_ll, heval]
      by_cases hi : i.1 < k <;> simp [τ, τfun, hi, hll, hrl]
    · simp only [coupleSpliceSwap, Function.comp_apply, he_lr, heval]
      simp [τ, τfun, hrr]
    · simp only [coupleSpliceSwap, spliceExp_apply, Function.comp_apply, he_rl, heval]
      by_cases hi : i.1 < k <;> simp [τ, τfun, hi, hll, hrl]
    · simp only [coupleSpliceSwap, Function.comp_apply, he_rr, heval]
      simp [τ, τfun, hlr]
  rw [hcomp]
  exact hmp_e.comp (hmp_τ.comp hmp_esymm)

/-- Applying `coupleSpliceSwap n k` preserves the first-$k$ prefix `expPrefix k` of the first
coordinate. -/
theorem expPrefix_coupleSpliceSwap_fst {n : ℕ} (k : ℕ)
    (q : ExpResampleSample n × ExpResampleSample n) :
    expPrefix k (coupleSpliceSwap n k q).1 = expPrefix k q.1 := by
  ext i; by_cases hi : i.1 < k <;> simp [coupleSpliceSwap, expPrefix_def, hi]

/-- For $k \ge 1$, `expMatchedCostResampled k j` equals `expMatchedCost j ∘ expSwap n k`. -/
theorem expMatchedCostResampled_eq_comp_expSwap {n k j : ℕ} (hk1 : 1 ≤ k)
    (u : ExpResampleSample n) :
    expMatchedCostResampled k j u = expMatchedCost j (expSwap n k u) := by
  by_cases hkn : k ≤ n
  · have hstep : ∀ i : ℕ, expStep (n := n) i (expSwap n k u) =
        if i = k then expStepCopy (n := n) k u else expStep (n := n) i u := by
      intro i
      by_cases hik : i = k
      · subst hik; rw [expStep_def, expStepCopy_def, expSwap_def]; simp [hk1, hkn]
      · rw [expStep_def, expStep_def]
        by_cases hi : 1 ≤ i ∧ i ≤ n
        · rw [expSwap_def]
          have hne : (⟨i - 1, by omega⟩ : Fin n) ≠ ⟨k - 1, by omega⟩ := by
            intro heq; have hval : i - 1 = k - 1 := congrArg Fin.val heq; omega
          simp [hik, hi, hk1, hkn, hne]
        · simp [hik, hi]
    rw [expMatchedCost_def, expMatchedCostResampled_def]
    by_cases hjk : j < k
    · simp only [hjk, ite_true, expMatchedCost_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := by have := (Finset.mem_Icc.mp hi).2; omega
      rw [hstep i]; simp [hik]
    · simp only [hjk, ite_false]
      have hmem : k ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
      rw [← Finset.sum_erase_add _ _ hmem, hstep k]
      simp only [ite_true]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hstep i]; simp [Finset.ne_of_mem_erase hi]
  · have hnot : ¬ (1 ≤ k ∧ k ≤ n) := by omega
    have hswap : expSwap n k u = u := by rw [expSwap_def]; simp [hnot]
    rw [hswap, expMatchedCostResampled_def]
    split_ifs with hjk
    · rfl
    · have hmem : k ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
      rw [expMatchedCost_def, ← Finset.sum_erase_add _ _ hmem]; congr 1
      rw [expStep_def, expStepCopy_def]; simp [hnot]

/-- For $k \ge 1$, `weibullMatchedCostResampled d k j` equals
`weibullMatchedCost d j ∘ expSwap n k`. -/
theorem weibullMatchedCostResampled_eq_comp_expSwap {n k j : ℕ} (d : ℝ) (hk1 : 1 ≤ k)
    (u : ExpResampleSample n) :
    weibullMatchedCostResampled d k j u = weibullMatchedCost d j (expSwap n k u) := by
  rw [weibullMatchedCostResampled_def, weibullMatchedCost_def,
    expMatchedCostResampled_eq_comp_expSwap hk1 u]

/-- For $k \ge 1$, `bulkCostResampled d α κ k` equals `bulkCost d α κ ∘ expSwap n k`. -/
theorem bulkCostResampled_eq_comp_expSwap {n k : ℕ} (d α : ℝ) (κ : ℕ) (hk1 : 1 ≤ k)
    (u : ExpResampleSample n) :
    bulkCostResampled d α κ k u = bulkCost d α κ (expSwap n k u) := by
  rw [bulkCostResampled_def, bulkCost_def]
  exact Finset.sum_congr rfl fun j _ ↦ weibullMatchedCostResampled_eq_comp_expSwap d hk1 u

private lemma abs_rpow_le_rpow_abs (x p : ℝ) : |x ^ p| ≤ |x| ^ p := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.rpow_def_of_neg hx, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_neg hx, Real.rpow_def_of_pos (neg_pos.mpr hx), ← Real.log_neg_eq_log]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  · by_cases hp : p = 0 <;> simp [hp]
  · rw [abs_of_pos hx, abs_of_pos (Real.rpow_pos_of_pos hx p)]

private lemma add_rpow_le_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp.le
      _ = (2 : ℝ) ^ p * b ^ p := Real.mul_rpow (by norm_num) hb
      _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg ha p]) (by positivity)
  · calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp.le
      _ = (2 : ℝ) ^ p * a ^ p := Real.mul_rpow (by norm_num) ha
      _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hb p]) (by positivity)

private lemma integrable_bulkCost_splice {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ) (κ k : ℕ)
    (ω : ExpResampleSample n) :
    Integrable (fun z ↦ bulkCost d α κ (spliceExp k ω.1 z.1, z.2))
      (expResampleMeasure n) := by
  have hp : 0 < 1 / d := div_pos one_pos hd
  have hfn : (fun z : ExpResampleSample n ↦ bulkCost d α κ (spliceExp k ω.1 z.1, z.2)) =
      fun z ↦ ∑ j ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ),
        weibullMatchedCost d j (spliceExp k ω.1 z.1, z.2) :=
    funext fun _ ↦ bulkCost_def d α κ _
  rw [hfn]
  refine integrable_finsetSum _ fun j _ ↦ ?_
  let Cj : ℝ := ∑ i ∈ Finset.Icc 1 j, |expStep i ω|
  have hdom : Integrable
      (fun z : ExpResampleSample n ↦
        (2 : ℝ) ^ (1 / d) * (Cj ^ (1 / d) + (weibullMatchedCost d j z) ^ (1 : ℝ)))
      (expResampleMeasure n) :=
    ((integrable_const _).add (integrable_weibullMatchedCost_rpow one_pos hd j)).const_mul _
  have hmeas : Measurable (fun z : ExpResampleSample n ↦
      weibullMatchedCost d j (spliceExp k ω.1 z.1, z.2)) :=
    (measurable_weibullMatchedCost d j).comp
      (((measurable_spliceExp k).comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  have hall : ∀ᵐ z ∂expResampleMeasure n, ∀ i ∈ Finset.Icc 1 j, 0 ≤ expStep i z :=
    (ae_all_iff.mpr fun i ↦ ae_nonneg_expStep (n := n) i).mono fun z hz i _ ↦ hz i
  filter_upwards [hall, ae_nonneg_expMatchedCost (n := n) j] with z hz hzY
  rw [Real.norm_eq_abs, weibullMatchedCost_def]
  have hsum_le : |expMatchedCost j (spliceExp k ω.1 z.1, z.2)| ≤ Cj + expMatchedCost j z := by
    rw [expMatchedCost_def, expMatchedCost_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hzi : 0 ≤ expStep i z := hz i hi
    have hC_nn : 0 ≤ |expStep i ω| := abs_nonneg _
    rw [expStep_def]
    split_ifs with h_in
    · by_cases hlt : (⟨i - 1, by omega⟩ : Fin n).1 < k
      · have heq : (spliceExp k ω.1 z.1, z.2).1 ⟨i - 1, by omega⟩ = expStep i ω := by
          simp only [spliceExp_apply, hlt, ↓reduceIte]; rw [expStep_def]; simp [h_in]
        rw [heq]; linarith
      · have heq : (spliceExp k ω.1 z.1, z.2).1 ⟨i - 1, by omega⟩ = expStep i z := by
          simp only [spliceExp_apply, hlt, ↓reduceIte]; rw [expStep_def]; simp [h_in]
        rw [heq, abs_of_nonneg hzi]; linarith
    · simp only [abs_zero]; positivity
  have hCj_nn : 0 ≤ Cj := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc |(expMatchedCost j (spliceExp k ω.1 z.1, z.2)) ^ (1 / d)|
      ≤ |expMatchedCost j (spliceExp k ω.1 z.1, z.2)| ^ (1 / d) := abs_rpow_le_rpow_abs _ _
    _ ≤ (Cj + expMatchedCost j z) ^ (1 / d) := Real.rpow_le_rpow (abs_nonneg _) hsum_le hp.le
    _ ≤ (2 : ℝ) ^ (1 / d) * (Cj ^ (1 / d) + (expMatchedCost j z) ^ (1 / d)) :=
        add_rpow_le_mul hCj_nn hzY hp
    _ = (2 : ℝ) ^ (1 / d) * (Cj ^ (1 / d) + (weibullMatchedCost d j z) ^ (1 : ℝ)) := by
        rw [weibullMatchedCost_def, Real.rpow_one]

private lemma bulkCondExp_eq_integral_resample {n : ℕ} (d α : ℝ) (κ k : ℕ)
    (ω : ExpResampleSample n) :
    bulkCondExp d α κ k ω =
      ∫ z, bulkCost d α κ (spliceExp k ω.1 z.1, z.2) ∂expResampleMeasure n := by
  rw [bulkCondExp_def]
  have hmp : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]; exact measurePreserving_fst
  let g : ExpSample n → ℝ := fun u ↦ bulkCost d α κ (spliceExp k ω.1 u, u)
  have hg : Measurable g :=
    (measurable_bulkCost d α κ).comp
      (((measurable_spliceExp k).comp (measurable_const.prodMk measurable_id)).prodMk measurable_id)
  calc ∫ u, g u ∂expIncrementMeasure n
      = ∫ u, g u ∂(expResampleMeasure n).map Prod.fst := by rw [hmp.map_eq]
    _ = ∫ z, g z.1 ∂expResampleMeasure n :=
        integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)
    _ = ∫ z, bulkCost d α κ (spliceExp k ω.1 z.1, z.2) ∂expResampleMeasure n :=
        integral_congr_ae (.of_forall fun _ ↦ bulkCost_eq_of_fst_eq d α κ rfl)

/-- Resampling representation of $\widehat{\Delta}_{n,k}$ in equation (3.7): for
$d > 0$ and $k \ge 1$, $\widehat{\Delta}_{n,k}(\omega) = \int (W_{n,2} - W_{n,2}^k)
(\mathrm{spliceExp}_k(\omega_1, z_1), z_2)\,\mathrm{d}P(z)$. -/
theorem martingaleDiff_eq_integral_sub {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ) (κ k : ℕ)
    (hk1 : 1 ≤ k) (ω : ExpResampleSample n) :
    martingaleDiff d α κ k ω =
      ∫ z, (bulkCost d α κ (spliceExp k ω.1 z.1, z.2) -
        bulkCostResampled d α κ k (spliceExp k ω.1 z.1, z.2)) ∂expResampleMeasure n := by
  have hmp_fst : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]; exact measurePreserving_fst
  have hmp_swap : MeasurePreserving (Prod.fst ∘ expSwap n k)
      (expResampleMeasure n) (expIncrementMeasure n) :=
    hmp_fst.comp (measurePreserving_expSwap n k)
  have hsp_swap : ∀ z : ExpResampleSample n,
      (expSwap n k (spliceExp k ω.1 z.1, z.2)).1 =
        spliceExp (k - 1) ω.1 (expSwap n k z).1 := by
    intro z; ext i
    by_cases hkn : k ≤ n
    · have hk_and : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
      rw [expSwap_def, expSwap_def]; simp only [hk_and]
      by_cases hik : i = ⟨k - 1, by omega⟩
      · subst hik; simp
      · have hval : i.1 ≠ k - 1 := fun h ↦ hik (Fin.ext h)
        by_cases hlt : i.1 < k
        · have hlt' : i.1 < k - 1 := by omega
          simp [hik, hlt, hlt']
        · have hlt' : ¬ i.1 < k - 1 := by omega
          simp [hik, hlt, hlt']
    · have hnot : ¬ (1 ≤ k ∧ k ≤ n) := by omega
      have hlt : i.1 < k := by have := i.2; omega
      have hlt' : i.1 < k - 1 := by have := i.2; omega
      rw [expSwap_def, expSwap_def]; simp [hnot, hlt, hlt']
  have hterm2_eq : ∀ z : ExpResampleSample n,
      bulkCostResampled d α κ k (spliceExp k ω.1 z.1, z.2) =
        bulkCost d α κ (spliceExp (k - 1) ω.1 (expSwap n k z).1, (expSwap n k z).1) := fun z ↦ by
    rw [bulkCostResampled_eq_comp_expSwap d α κ hk1]
    exact bulkCost_eq_of_fst_eq d α κ (hsp_swap z)
  have hint1 : Integrable (fun z ↦ bulkCost d α κ (spliceExp k ω.1 z.1, z.2))
      (expResampleMeasure n) := integrable_bulkCost_splice hd α κ k ω
  have hint2 : Integrable (fun z ↦ bulkCostResampled d α κ k (spliceExp k ω.1 z.1, z.2))
      (expResampleMeasure n) := by
    have hint_base := integrable_bulkCost_splice hd α κ (k - 1) ω
    have hcomp : (fun z ↦ bulkCostResampled d α κ k (spliceExp k ω.1 z.1, z.2)) =
        (fun z ↦ bulkCost d α κ (spliceExp (k - 1) ω.1 z.1, z.2)) ∘ expSwap n k := by
      ext z; simp only [Function.comp_apply, hterm2_eq z]
      exact bulkCost_eq_of_fst_eq d α κ rfl
    rw [hcomp]
    exact (measurePreserving_expSwap n k).integrable_comp_of_integrable hint_base
  rw [integral_sub hint1 hint2, martingaleDiff_def,
    ← bulkCondExp_eq_integral_resample d α κ k ω]
  congr 1
  rw [bulkCondExp_def]
  let g₂ : ExpSample n → ℝ := fun u ↦ bulkCost d α κ (spliceExp (k - 1) ω.1 u, u)
  have hg₂ : Measurable g₂ :=
    (measurable_bulkCost d α κ).comp
      (((measurable_spliceExp (k - 1)).comp (measurable_const.prodMk measurable_id)).prodMk
        measurable_id)
  calc ∫ u, g₂ u ∂expIncrementMeasure n
      = ∫ u, g₂ u ∂(expResampleMeasure n).map (Prod.fst ∘ expSwap n k) := by rw [hmp_swap.map_eq]
    _ = ∫ z, g₂ (expSwap n k z).1 ∂expResampleMeasure n :=
        integral_map hmp_swap.measurable.aemeasurable
          (hmp_swap.map_eq.symm ▸ hg₂.aestronglyMeasurable)
    _ = ∫ z, bulkCostResampled d α κ k (spliceExp k ω.1 z.1, z.2) ∂expResampleMeasure n :=
        integral_congr_ae (.of_forall fun z ↦ (hterm2_eq z).symm)

/-- Strong measurability of `x ↦ bulkCondExp d α κ k (x, 0)` on `ExpSample n`. -/
theorem stronglyMeasurable_bulkCondExp_sample {n : ℕ} (d α : ℝ) (κ k : ℕ) :
    StronglyMeasurable (fun x : ExpSample n ↦ bulkCondExp d α κ k (x, 0)) := by
  let F : ExpSample n → ExpSample n → ℝ := fun x z ↦ bulkCost d α κ (spliceExp k x z, z)
  have hF_meas : Measurable (Function.uncurry F) :=
    (measurable_bulkCost d α κ).comp ((measurable_spliceExp k).prodMk measurable_snd)
  simpa [F, bulkCondExp_def] using
    hF_meas.stronglyMeasurable.integral_prod_right (ν := expIncrementMeasure n)

/-- Factorization of `bulkCondExp d α κ k` through the coordinate prefix `expPrefix k`. -/
theorem bulkCondExp_eq_comp_expPrefix {n : ℕ} (d α : ℝ) (κ k : ℕ)
    (ω : ExpResampleSample n) :
    bulkCondExp d α κ k ω = bulkCondExp d α κ k (expPrefix k ω, 0) := by
  rw [bulkCondExp_def, bulkCondExp_def]
  congr 1; ext z
  have hsp : spliceExp k ω.1 z = spliceExp k (expPrefix k ω) z := by
    ext i; by_cases hi : i.1 < k <;> simp [expPrefix_def, hi]
  rw [hsp]

/-- Strong measurability of `bulkCondExp d α κ k` with respect to the prefix $\sigma$-algebra
`MeasurableSpace.comap (expPrefix k) inferInstance`. -/
theorem stronglyMeasurable_comap_expPrefix_bulkCondExp {n : ℕ} (d α : ℝ) (κ k : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (expPrefix (n := n) k) inferInstance]
      (bulkCondExp (n := n) d α κ k) := by
  have hcomp : bulkCondExp (n := n) d α κ k =
      (fun x : ExpSample n ↦ bulkCondExp d α κ k (x, 0)) ∘ expPrefix k :=
    funext (bulkCondExp_eq_comp_expPrefix d α κ k)
  rw [hcomp]
  exact (stronglyMeasurable_bulkCondExp_sample d α κ k).comp_measurable
    (measurable_iff_comap_le.mpr le_rfl)

/-- Strong measurability of `martingaleDiff d α κ k` with respect to the prefix $\sigma$-algebra
`MeasurableSpace.comap (expPrefix k) inferInstance`. -/
theorem stronglyMeasurable_comap_expPrefix_martingaleDiff {n : ℕ} (d α : ℝ) (κ k : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (expPrefix (n := n) k) inferInstance]
      (martingaleDiff (n := n) d α κ k) := by
  rw [show martingaleDiff (n := n) d α κ k =
      fun ω ↦ bulkCondExp d α κ k ω - bulkCondExp d α κ (k - 1) ω from
    funext (martingaleDiff_def d α κ k)]
  exact (stronglyMeasurable_comap_expPrefix_bulkCondExp d α κ k).sub
    ((stronglyMeasurable_comap_expPrefix_bulkCondExp d α κ (k - 1)).mono
      (comap_expPrefix_mono (Nat.sub_le k 1)))

private lemma stronglyMeasurable_bulkCondExp_ambient {n : ℕ} (d α : ℝ) (κ k : ℕ) :
    StronglyMeasurable (bulkCondExp (n := n) d α κ k) :=
  (stronglyMeasurable_comap_expPrefix_bulkCondExp d α κ k).mono (measurable_expPrefix k).comap_le

/-- Ambient strong measurability of `martingaleDiff d α κ k` on `ExpResampleSample n`. -/
theorem stronglyMeasurable_martingaleDiff_ambient {n : ℕ} (d α : ℝ) (κ k : ℕ) :
    StronglyMeasurable (martingaleDiff (n := n) d α κ k) :=
  (stronglyMeasurable_comap_expPrefix_martingaleDiff d α κ k).mono
    (measurable_expPrefix k).comap_le

private lemma memLp_finsetSum_fun {Ω₀ ι : Type*} [MeasurableSpace Ω₀] (s : Finset ι)
    {μ : Measure Ω₀} {f : ι → Ω₀ → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_cons _]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- For $d > 0$, the bulk cost `bulkCost d α κ` belongs to $L^2$ under
`expResampleMeasure n`. -/
theorem memLp_bulkCost {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ) (κ : ℕ) :
    MemLp (bulkCost (n := n) d α κ) 2 (expResampleMeasure n) := by
  rw [show bulkCost (n := n) d α κ =
      fun ω ↦ ∑ i ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ), weibullMatchedCost d i ω
    from funext (bulkCost_def d α κ)]
  refine memLp_finsetSum_fun _ fun i _ ↦ ?_
  refine (memLp_two_iff_integrable_sq (measurable_weibullMatchedCost d i).aestronglyMeasurable).mpr
    ?_
  refine (integrable_weibullMatchedCost_rpow (r := 2) two_pos hd i).congr ?_
  filter_upwards with ω
  exact Real.rpow_natCast (weibullMatchedCost d i ω) 2

/-- Elementary integer-power Jensen inequality $\left|\int z, g(z)\,\mathrm{d}\mu\right|^r \le
\int z, |g(z)|^r\,\mathrm{d}\mu$ on a probability space. -/
theorem pow_abs_integral_le_integral_abs_pow {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {g : Ω₀ → ℝ} (r : ℕ)
    (hg_meas : AEStronglyMeasurable g μ) (hg_int : Integrable (fun z ↦ |g z| ^ r) μ) :
    |∫ z, g z ∂μ| ^ r ≤ ∫ z, |g z| ^ r ∂μ := by
  have htan_gen : ∀ (k : ℕ) (m u : ℝ), 0 ≤ m → 0 ≤ u →
      m ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * m ^ k * (u - m) ≤ u ^ (k + 1) := by
    intro k m u hm hu
    induction k with
    | zero => simp
    | succ j ih =>
      have hstep : u ^ (j + 2) - m ^ (j + 2) - ((j + 2 : ℕ) : ℝ) * m ^ (j + 1) * (u - m) =
          u * (u ^ (j + 1) - m ^ (j + 1) - ((j + 1 : ℕ) : ℝ) * m ^ j * (u - m)) +
            ((j + 1 : ℕ) : ℝ) * m ^ j * (u - m) ^ 2 := by push_cast; ring
      have h1 : 0 ≤ u * (u ^ (j + 1) - m ^ (j + 1) - ((j + 1 : ℕ) : ℝ) * m ^ j * (u - m)) :=
        mul_nonneg hu (by linarith)
      have h2 : 0 ≤ ((j + 1 : ℕ) : ℝ) * m ^ j * (u - m) ^ 2 := by positivity
      linarith
  rcases r with _ | k
  · simp [probReal_univ]
  · have hg1 : Integrable (fun z ↦ |g z|) μ := by
      refine ((integrable_const (1 : ℝ)).add hg_int).mono' hg_meas.norm ?_
      filter_upwards with z
      simp only [Pi.add_apply, Real.norm_of_nonneg (abs_nonneg _)]
      rcases le_or_gt |g z| 1 with hz | hz
      · linarith [pow_nonneg (abs_nonneg (g z)) (k + 1)]
      · have : |g z| ≤ |g z| ^ (k + 1) := by
          simpa using pow_le_pow_right₀ hz.le (Nat.succ_pos k)
        linarith
    let m : ℝ := ∫ z, |g z| ∂μ
    have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
    have habs_le : |∫ z, g z ∂μ| ^ (k + 1) ≤ m ^ (k + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs (f := g) (μ := μ)) (k + 1)
    let c : ℝ := ((k + 1 : ℕ) : ℝ) * m ^ k
    have hsub_int : Integrable (fun z ↦ |g z| - m) μ := hg1.sub (integrable_const m)
    have hmul_int : Integrable (fun z ↦ c * (|g z| - m)) μ := hsub_int.const_mul c
    have hlin_int : Integrable (fun z ↦ m ^ (k + 1) + c * (|g z| - m)) μ :=
      (integrable_const _).add hmul_int
    have hmono := integral_mono hlin_int hg_int fun z ↦ htan_gen k m |g z| hm_nn (abs_nonneg _)
    have heval : ∫ z, (m ^ (k + 1) + c * (|g z| - m)) ∂μ = m ^ (k + 1) := by
      rw [integral_add (integrable_const _) hmul_int, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_sub hg1 (integrable_const m), integral_const, probReal_univ,
        one_smul, show (∫ z, |g z| ∂μ) - m = 0 from sub_self m, mul_zero, add_zero]
    rw [heval] at hmono
    exact habs_le.trans hmono

private lemma memLp_two_bulkCondExp {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ) (κ k : ℕ) :
    MemLp (bulkCondExp (n := n) d α κ k) 2 (expResampleMeasure n) := by
  refine (memLp_two_iff_integrable_sq
    (stronglyMeasurable_bulkCondExp_ambient d α κ k).aestronglyMeasurable).mpr ?_
  have hsq_orig : Integrable (fun u : ExpResampleSample n ↦ |bulkCost d α κ u| ^ 2)
      (expResampleMeasure n) := by
    simpa [sq_abs] using (memLp_bulkCost (n := n) hd α κ).integrable_sq
  have hmp_fst : MeasurePreserving Prod.fst
      ((expResampleMeasure n).prod (expResampleMeasure n)) (expResampleMeasure n) :=
    measurePreserving_fst
  have hmp := hmp_fst.comp (measurePreserving_coupleSpliceSwap n k)
  have hint_prod : Integrable
      (fun q : ExpResampleSample n × ExpResampleSample n ↦
        |bulkCost d α κ (spliceExp k q.1.1 q.2.1, q.2.2)| ^ 2)
      ((expResampleMeasure n).prod (expResampleMeasure n)) :=
    hmp.integrable_comp_of_integrable hsq_orig
  have hae_slice : ∀ᵐ ω ∂expResampleMeasure n,
      Integrable (fun z ↦ |bulkCost d α κ (spliceExp k ω.1 z.1, z.2)| ^ 2)
        (expResampleMeasure n) :=
    ((integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod).1
  have hint_outer : Integrable
      (fun ω ↦ ∫ z, |bulkCost d α κ (spliceExp k ω.1 z.1, z.2)| ^ 2 ∂expResampleMeasure n)
      (expResampleMeasure n) := hint_prod.integral_prod_left
  refine hint_outer.mono'
    ((stronglyMeasurable_bulkCondExp_ambient d α κ k).pow 2).aestronglyMeasurable ?_
  filter_upwards [hae_slice] with ω hω_int
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, bulkCondExp_eq_integral_resample d α κ k ω]
  have hmeas_g : Measurable (fun z : ExpResampleSample n ↦
      bulkCost d α κ (spliceExp k ω.1 z.1, z.2)) :=
    (measurable_bulkCost d α κ).comp
      (((measurable_spliceExp k).comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd)
  exact pow_abs_integral_le_integral_abs_pow 2 hmeas_g.aestronglyMeasurable hω_int

/-- For $d > 0$, every martingale difference $\widehat{\Delta}_{n,k}$ belongs to $L^2$. -/
theorem memLp_two_martingaleDiff {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ) (κ k : ℕ) :
    MemLp (martingaleDiff (n := n) d α κ k) 2 (expResampleMeasure n) := by
  rw [show martingaleDiff (n := n) d α κ k =
      fun ω ↦ bulkCondExp d α κ k ω - bulkCondExp d α κ (k - 1) ω from
    funext (martingaleDiff_def d α κ k)]
  exact (memLp_two_bulkCondExp hd α κ k).sub (memLp_two_bulkCondExp hd α κ (k - 1))

/-- For $d > 0$, every martingale difference $\widehat{\Delta}_{n,k}$ is integrable. -/
theorem integrable_martingaleDiff {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ) (κ k : ℕ) :
    Integrable (martingaleDiff (n := n) d α κ k) (expResampleMeasure n) :=
  (memLp_two_martingaleDiff hd α κ k).integrable one_le_two

private lemma integrable_bulkCondExp {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ) (κ k : ℕ) :
    Integrable (bulkCondExp (n := n) d α κ k) (expResampleMeasure n) :=
  (memLp_two_bulkCondExp hd α κ k).integrable one_le_two

/-- Conditional expectation identity $\mathbb{E}[W_{n,2} \mid \sigma(X_1, \dots, X_k)] =
\mathrm{bulkCondExp}\ d\ \alpha\ \kappa\ k$ almost surely for $d > 0$. -/
theorem condExp_comap_expPrefix_bulkCost_ae_eq {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ) (κ k : ℕ) :
    (expResampleMeasure n)[bulkCost d α κ |
      MeasurableSpace.comap (expPrefix (n := n) k) inferInstance] =ᵐ[expResampleMeasure n]
      bulkCondExp d α κ k := by
  have hm := (measurable_expPrefix (n := n) k).comap_le
  have hmp_fst : MeasurePreserving Prod.fst
      ((expResampleMeasure n).prod (expResampleMeasure n)) (expResampleMeasure n) :=
    measurePreserving_fst
  have hmp := hmp_fst.comp (measurePreserving_coupleSpliceSwap n k)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm
    ((memLp_bulkCost (n := n) hd α κ).integrable one_le_two)
    (fun s _ _ ↦ (integrable_bulkCondExp hd α κ k).integrableOn)
    (fun s hs _ ↦ ?_)
    (stronglyMeasurable_comap_expPrefix_bulkCondExp d α κ k).aestronglyMeasurable).symm
  rcases hs with ⟨t, ht, rfl⟩
  have hs_amb : MeasurableSet (expPrefix (n := n) k ⁻¹' t) :=
    ht.preimage (measurable_expPrefix k)
  let H : ExpResampleSample n → ℝ := (expPrefix k ⁻¹' t).indicator (bulkCost d α κ)
  have hH_int : Integrable H (expResampleMeasure n) :=
    ((memLp_bulkCost (n := n) hd α κ).integrable one_le_two).indicator hs_amb
  have hH_prod : Integrable (H ∘ (Prod.fst ∘ coupleSpliceSwap n k))
      ((expResampleMeasure n).prod (expResampleMeasure n)) :=
    hmp.integrable_comp_of_integrable hH_int
  have hpt : ∀ ω : ExpResampleSample n,
      (expPrefix k ⁻¹' t).indicator (bulkCondExp d α κ k) ω =
        ∫ z, H ((coupleSpliceSwap n k (ω, z)).1) ∂expResampleMeasure n := by
    intro ω
    by_cases hω : ω ∈ expPrefix k ⁻¹' t
    · have hz_mem : ∀ z, (coupleSpliceSwap n k (ω, z)).1 ∈ expPrefix k ⁻¹' t := fun z ↦ by
        simpa [mem_preimage, expPrefix_coupleSpliceSwap_fst k (ω, z)] using hω
      rw [indicator_of_mem hω, bulkCondExp_eq_integral_resample d α κ k ω]
      exact integral_congr_ae (.of_forall fun z ↦ (indicator_of_mem (hz_mem z) _).symm)
    · have hz_nmem : ∀ z, (coupleSpliceSwap n k (ω, z)).1 ∉ expPrefix k ⁻¹' t := fun z ↦ by
        simpa [mem_preimage, expPrefix_coupleSpliceSwap_fst k (ω, z)] using hω
      rw [indicator_of_notMem hω,
        integral_congr_ae (.of_forall fun z ↦ indicator_of_notMem (hz_nmem z) _), integral_zero]
  rw [← integral_indicator hs_amb, ← integral_indicator hs_amb]
  calc ∫ ω, (expPrefix k ⁻¹' t).indicator (bulkCondExp d α κ k) ω ∂expResampleMeasure n
      = ∫ ω, ∫ z, H ((coupleSpliceSwap n k (ω, z)).1) ∂expResampleMeasure n
          ∂expResampleMeasure n := integral_congr_ae (.of_forall hpt)
    _ = ∫ q, (H ∘ (Prod.fst ∘ coupleSpliceSwap n k)) q
          ∂(expResampleMeasure n).prod (expResampleMeasure n) :=
        (integral_prod _ hH_prod).symm
    _ = ∫ ω, H ω ∂expResampleMeasure n := by
        calc ∫ q, (H ∘ (Prod.fst ∘ coupleSpliceSwap n k)) q
              ∂(expResampleMeasure n).prod (expResampleMeasure n)
            = ∫ ω, H ω ∂((expResampleMeasure n).prod (expResampleMeasure n)).map
                (Prod.fst ∘ coupleSpliceSwap n k) :=
              (integral_map hmp.measurable.aemeasurable
                (hmp.map_eq.symm ▸ hH_int.aestronglyMeasurable)).symm
          _ = ∫ ω, H ω ∂expResampleMeasure n := by rw [hmp.map_eq]

/-- Martingale difference property $\mathbb{E}[\widehat{\Delta}_{n,k} \mid \mathcal{F}_{k-1}] = 0$
almost surely for $d > 0$ and $k \ge 1$. -/
theorem condExp_comap_expPrefix_martingaleDiff_ae_eq_zero {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ)
    (κ k : ℕ) (hk1 : 1 ≤ k) :
    (expResampleMeasure n)[martingaleDiff d α κ k |
      MeasurableSpace.comap (expPrefix (n := n) (k - 1)) inferInstance] =ᵐ[expResampleMeasure n]
      0 := by
  let _ := hk1
  have hm₁ := (measurable_expPrefix (n := n) (k - 1)).comap_le
  have hm₂ := (measurable_expPrefix (n := n) k).comap_le
  have hm₁₂ := comap_expPrefix_mono (n := n) (Nat.sub_le k 1)
  have hsub : martingaleDiff (n := n) d α κ k =
      bulkCondExp d α κ k - bulkCondExp d α κ (k - 1) :=
    funext (martingaleDiff_def d α κ k)
  rw [hsub]
  refine (condExp_sub (integrable_bulkCondExp hd α κ k)
    (integrable_bulkCondExp hd α κ (k - 1)) _).trans ?_
  have h1 : (expResampleMeasure n)[bulkCondExp d α κ k |
        MeasurableSpace.comap (expPrefix (n := n) (k - 1)) inferInstance] =ᵐ[expResampleMeasure n]
      (expResampleMeasure n)[bulkCost d α κ |
        MeasurableSpace.comap (expPrefix (n := n) (k - 1)) inferInstance] :=
    (condExp_congr_ae (condExp_comap_expPrefix_bulkCost_ae_eq hd α κ k).symm).trans
      (condExp_condExp_of_le hm₁₂ hm₂)
  have h2 : (expResampleMeasure n)[bulkCondExp d α κ (k - 1) |
        MeasurableSpace.comap (expPrefix (n := n) (k - 1)) inferInstance] =
      bulkCondExp d α κ (k - 1) :=
    condExp_of_stronglyMeasurable hm₁
      (stronglyMeasurable_comap_expPrefix_bulkCondExp d α κ (k - 1))
      (integrable_bulkCondExp hd α κ (k - 1))
  filter_upwards [h1, condExp_comap_expPrefix_bulkCost_ae_eq hd α κ (k - 1)] with ω hω1 hω2
  simp [Pi.sub_apply, hω1, h2, hω2]

/-- Pairwise $L^2$-orthogonality $\mathbb{E}[\widehat{\Delta}_{n,j} \widehat{\Delta}_{n,k}] = 0$
for $j \ne k$ and $d > 0$. -/
theorem integral_martingaleDiff_mul_eq_zero {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ) (κ j k : ℕ)
    (hjk : j ≠ k) :
    ∫ ω, martingaleDiff d α κ j ω * martingaleDiff d α κ k ω ∂expResampleMeasure n = 0 := by
  have hlt : ∀ a b : ℕ, a < b →
      ∫ ω, martingaleDiff d α κ a ω * martingaleDiff d α κ b ω ∂expResampleMeasure n = 0 := by
    intro a b hab
    have hm := (measurable_expPrefix (n := n) (b - 1)).comap_le
    have ha_sm : StronglyMeasurable[MeasurableSpace.comap (expPrefix (n := n) (b - 1))
        inferInstance] (martingaleDiff (n := n) d α κ a) :=
      (stronglyMeasurable_comap_expPrefix_martingaleDiff d α κ a).mono
        (comap_expPrefix_mono (by omega))
    have hprod_int : Integrable (martingaleDiff (n := n) d α κ a * martingaleDiff (n := n) d α κ b)
        (expResampleMeasure n) :=
      (memLp_two_martingaleDiff hd α κ a).integrable_mul (memLp_two_martingaleDiff hd α κ b)
    have hcond : (expResampleMeasure n)[martingaleDiff (n := n) d α κ a *
        martingaleDiff (n := n) d α κ b |
        MeasurableSpace.comap (expPrefix (n := n) (b - 1)) inferInstance]
        =ᵐ[expResampleMeasure n] 0 :=
      (condExp_mul_of_stronglyMeasurable_left ha_sm hprod_int
        (integrable_martingaleDiff hd α κ b)).trans
        ((condExp_comap_expPrefix_martingaleDiff_ae_eq_zero hd α κ b (by omega)).mono
          fun _ hω ↦ by simp [hω])
    change ∫ ω, (martingaleDiff (n := n) d α κ a * martingaleDiff (n := n) d α κ b) ω
      ∂expResampleMeasure n = 0
    rw [← integral_condExp hm, integral_congr_ae hcond]; simp
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hlt j k h
  · simp_rw [mul_comm (martingaleDiff d α κ j _)]
    exact hlt k j h

/-- Martingale variance decomposition in equation (3.8): for $d > 0$,
$\mathrm{Var}(W_{n,2}) = \sum_{k=1}^{m_n} \mathbb{E}[\widehat{\Delta}_{n,k}^2]$. -/
theorem variance_bulkCost_eq_sum_martingaleDiff_sq {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ)
    (κ : ℕ) :
    Var[bulkCost (n := n) d α κ; expResampleMeasure n] =
      ∑ k ∈ Finset.Icc 1 (bulkCutoff n κ),
        ∫ ω, (martingaleDiff d α κ k ω) ^ 2 ∂expResampleMeasure n := by
  rw [variance_eq_integral (measurable_bulkCost d α κ).aemeasurable]
  let s := Finset.Icc 1 (bulkCutoff n κ)
  have htel : ∀ ω, (bulkCost d α κ ω - ∫ ω', bulkCost d α κ ω' ∂expResampleMeasure n) ^ 2 =
      ∑ j ∈ s, ∑ k ∈ s, martingaleDiff d α κ j ω * martingaleDiff d α κ k ω := fun ω ↦ by
    rw [← sum_martingaleDiff_eq d α κ ω, sq, Finset.sum_mul_sum]
  simp_rw [htel]
  have hprod_int : ∀ j k : ℕ,
      Integrable (fun ω ↦ martingaleDiff d α κ j ω * martingaleDiff d α κ k ω)
        (expResampleMeasure n) := fun j k ↦
    (memLp_two_martingaleDiff hd α κ j).integrable_mul (memLp_two_martingaleDiff hd α κ k)
  rw [integral_finsetSum s fun j _ ↦ integrable_finsetSum s fun k _ ↦ hprod_int j k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum s fun j _ ↦ hprod_int k j]
  rw [Finset.sum_eq_single k
    (fun j _ hjk ↦ integral_martingaleDiff_mul_eq_zero hd α κ k j hjk.symm)
    (fun hnot ↦ (hnot hk).elim)]
  exact integral_congr_ae (.of_forall fun _ ↦ (sq _).symm)

end Papers.arxiv_2510_22701
