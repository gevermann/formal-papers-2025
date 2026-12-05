module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.ConditionedMixtures

import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Generating-Function and Subset-Kernel Helpers for Conditioned Ginibre Mixtures

This module provides polynomial coefficient extraction, radial-boundary circle-weight generating
series identities, rank-one determinant scaling, and Cauchy–Binet subset expectation sums used in
`ConditionedMixtureLaws` to prove Propositions 2.2 and 2.3 of `arXiv:2511.12654`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Real Topology

namespace Papers.arxiv_2511_12654

public section

/-- Unified rank-`#S` determinantal kernel summing modes indexed by `S : Finset (Fin N)` on
`{|z| > R}` when `isOuter = true` and on `{|z| < R}` when `isOuter = false`. -/
noncomputable def subsetRegionKernel (N : ℕ) (R : ℝ) (isOuter : Bool)
    (S : Finset (Fin N)) (z w : ℂ) : ℂ :=
  if isOuter then ginibreOuterSubsetKernel N R S z w
  else ginibreInnerSubsetKernel N R (Finset.univ \ S) z w

/-- Unfolding lemma for `subsetRegionKernel`. -/
theorem subsetRegionKernel_def (N : ℕ) (R : ℝ) (isOuter : Bool)
    (S : Finset (Fin N)) (z w : ℂ) :
    subsetRegionKernel N R isOuter S z w =
      if isOuter then ginibreOuterSubsetKernel N R S z w
      else ginibreInnerSubsetKernel N R (Finset.univ \ S) z w := by
  dsimp only [subsetRegionKernel]

/-- Mode-sum formula for `subsetRegionKernel` across both `isOuter = true` and `false`. -/
theorem subsetRegionKernel_eq (N : ℕ) (R : ℝ) (isOuter : Bool)
    (S : Finset (Fin N)) (z w : ℂ) :
    subsetRegionKernel N R isOuter S z w =
      if (if isOuter then R < ‖z‖ ∧ R < ‖w‖ else ‖z‖ < R ∧ ‖w‖ < R) then
        ∑ k ∈ S,
          (if isOuter then ginibreOuterMode N k.1 R z else ginibreInnerMode N k.1 R z) *
            starRingEnd ℂ
              (if isOuter then ginibreOuterMode N k.1 R w else ginibreInnerMode N k.1 R w)
      else 0 := by
  cases isOuter <;>
    simp [subsetRegionKernel_def, ginibreInnerSubsetKernel_def, ginibreOuterSubsetKernel_def,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]

/-- For `isOuter = true`, `subsetRegionKernel N R true U` is `ginibreOuterSubsetKernel N R U`. -/
theorem subsetRegionKernel_true (N : ℕ) (R : ℝ) (U : Finset (Fin N)) :
    subsetRegionKernel N R true U = ginibreOuterSubsetKernel N R U := by
  ext z w
  simp [subsetRegionKernel_def]

/-- For `isOuter = false`, `subsetRegionKernel N R false (Finset.univ \ U)` is
`ginibreInnerSubsetKernel N R U`. -/
theorem subsetRegionKernel_false_compl (N : ℕ) (R : ℝ) (U : Finset (Fin N)) :
    subsetRegionKernel N R false (Finset.univ \ U) = ginibreInnerSubsetKernel N R U := by
  ext z w
  simp [subsetRegionKernel_def, Finset.sdiff_sdiff_eq_self (Finset.subset_univ U)]

/-- Coefficient equality for degree-`≤ N` complex polynomials agreeing pointwise on `ℂ`. -/
theorem polynomial_coeff_eq_of_eval_eq {N : ℕ} (c d : ℕ → ℂ)
    (heval : ∀ t : ℂ,
      (∑ m ∈ Finset.range (N + 1), t ^ m * c m) = ∑ m ∈ Finset.range (N + 1), t ^ m * d m)
    {m : ℕ} (hm : m ≤ N) : c m = d m := by
  let p : Polynomial ℂ := ∑ r ∈ Finset.range (N + 1), Polynomial.monomial r (c r)
  let q : Polynomial ℂ := ∑ r ∈ Finset.range (N + 1), Polynomial.monomial r (d r)
  have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℂ) (t : ℂ),
      Polynomial.eval t (∑ r ∈ s, f r) = ∑ r ∈ s, Polynomial.eval t (f r) := by
    intro s f t
    change (Polynomial.evalRingHom t) (∑ r ∈ s, f r) = ∑ r ∈ s, (Polynomial.evalRingHom t) (f r)
    exact map_sum (Polynomial.evalRingHom t) f s
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℂ) (k : ℕ),
      (∑ r ∈ s, f r).coeff k = ∑ r ∈ s, (f r).coeff k := by
    classical
    intro s f k
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
  have hpq : p = q := by
    refine Polynomial.funext fun t ↦ ?_
    dsimp [p, q]
    rw [heval_sum, heval_sum]
    simp_rw [Polynomial.eval_monomial]
    simpa [mul_comm] using heval t
  have hcoeff := congrArg (fun P : Polynomial ℂ ↦ P.coeff m) hpq
  have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  dsimp [p, q] at hcoeff
  rw [hcoeff_sum, hcoeff_sum] at hcoeff
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', hm_mem,
    ↓reduceIte] at hcoeff
  exact hcoeff

/-- The event that some eigenvalue lies on the circle `{|z| = R}` has `ginibreMeasure N`-measure
zero. -/
theorem volume_pi_null_circle_event (N : ℕ) (R : ℝ) :
    (ginibreMeasure N) (⋃ i : Fin N, {lam : Fin N → ℂ | ‖lam i‖ = R}) = 0 := by
  let E_null : Set (Fin N → ℂ) := ⋃ i : Fin N, {lam : Fin N → ℂ | ‖lam i‖ = R}
  have hEnull_vol : (volume : Measure (Fin N → ℂ)) E_null = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    rw [MeasureTheory.volume_pi]
    have hcover : {lam : Fin N → ℂ | ‖lam i‖ = R} ⊆
        ⋃ n : ℕ, Set.univ.pi
          (Function.update (fun _ : Fin N ↦ Metric.closedBall (0 : ℂ) (n + 1)) i
            {z : ℂ | ‖z‖ = R}) := by
      intro lam hlam
      refine mem_iUnion.mpr ⟨Nat.ceil (∑ j : Fin N, ‖lam j‖), ?_⟩
      intro j _
      by_cases hj : j = i
      · subst hj; simpa using hlam
      · simp only [Function.update_of_ne hj, Metric.mem_closedBall, dist_zero_right]
        have hle1 : ‖lam j‖ ≤ ∑ k : Fin N, ‖lam k‖ :=
          Finset.single_le_sum (fun k _ ↦ norm_nonneg (lam k)) (Finset.mem_univ j)
        have hle2 : ∑ k : Fin N, ‖lam k‖ ≤ (Nat.ceil (∑ k : Fin N, ‖lam k‖) : ℝ) :=
          Nat.le_ceil _
        linarith
    refine measure_mono_null hcover (measure_iUnion_null fun n ↦ ?_)
    rw [MeasureTheory.Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [volume_norm_eq_zero R]
  have hEnull_meas : MeasurableSet E_null :=
    MeasurableSet.iUnion fun i ↦
      measurableSet_eq_fun
        (continuous_norm.measurable.comp (measurable_pi_apply i)) measurable_const
  rw [ginibreMeasure_def, withDensity_apply _ hEnull_meas]
  exact setLIntegral_measure_zero _ _ hEnull_vol

private lemma prod_circleWeight_eq_pow_on_outerCountEvent {N : ℕ} (R : ℝ) (t : ℂ)
    {m : ℕ} (hm : m ≤ N) {lam : Fin N → ℂ}
    (hno_eq : ∀ i : Fin N, ‖lam i‖ ≠ R) (hcnt : lam ∈ outerCountEvent N R m) :
    (∏ i : Fin N, if R < ‖lam i‖ then t else if ‖lam i‖ < R then (1 : ℂ) else 0) = t ^ m := by
  let S_out : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ R < ‖lam i‖)
  have hS_card : S_out.card = m := by
    rw [outerCountEvent_def] at hcnt
    exact hcnt
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N ↦ R < ‖lam i‖)]
  have hp1 : (∏ i ∈ S_out, if R < ‖lam i‖ then t else if ‖lam i‖ < R then (1 : ℂ) else 0) =
      t ^ m := by
    have hcongr : (∏ i ∈ S_out, if R < ‖lam i‖ then t else if ‖lam i‖ < R then (1 : ℂ) else 0) =
        ∏ _ ∈ S_out, t :=
      Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.prod_const, hS_card]
  have hp2 : (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬(R < ‖lam i‖)),
      if R < ‖lam i‖ then t else if ‖lam i‖ < R then (1 : ℂ) else 0) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hnot : ¬(R < ‖lam i‖) := (Finset.mem_filter.mp hi).2
    have hlt : ‖lam i‖ < R := lt_of_le_of_ne (not_lt.mp hnot) (hno_eq i)
    simp [hnot, hlt]
  have _ := hm
  rw [hp1, hp2, mul_one]

/-- Decomposition of the circle-weighted Ginibre expectation into a generating polynomial over
`outerCountEvent N R m` for `m ∈ {0, ..., N}`. -/
theorem integral_circleWeight_mul_obs_eq_sum_outerCountEvent {N : ℕ} (hN : 0 < N)
    (R : ℝ) (t : ℂ) (F : (Fin N → ℂ) → ℂ) (hF_meas : Measurable F)
    (hF_bound : ∃ C : ℝ, ∀ lam, ‖F lam‖ ≤ C) :
    (∫ lam : Fin N → ℂ,
      (∏ i : Fin N, if R < ‖lam i‖ then t else if ‖lam i‖ < R then (1 : ℂ) else 0) * F lam
      ∂(ginibreMeasure N)) =
    ∑ m ∈ Finset.range (N + 1),
      t ^ m * ∫ lam in outerCountEvent N R m, F lam ∂(ginibreMeasure N) := by
  classical
  have : IsProbabilityMeasure (ginibreMeasure N) := isProbabilityMeasure_ginibreMeasure hN
  let H : ℂ → ℂ := fun z ↦ if R < ‖z‖ then t else if ‖z‖ < R then (1 : ℂ) else 0
  have hH_meas : Measurable H :=
    Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
      measurable_const
      (Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        measurable_const measurable_const)
  let CH : ℝ := max ‖t‖ 1
  have hH_bound : ∀ z : ℂ, ‖H z‖ ≤ CH := fun z ↦ by
    dsimp [H, CH]
    split_ifs <;> simp
  have hprod_meas : Measurable (fun lam : Fin N → ℂ ↦ ∏ i : Fin N, H (lam i)) :=
    Finset.measurable_prod _ fun i _ ↦ hH_meas.comp (measurable_pi_apply i)
  have hprod_bound : ∀ lam : Fin N → ℂ, ‖∏ i : Fin N, H (lam i)‖ ≤ CH ^ N := fun lam ↦ by
    rw [norm_prod]
    calc (∏ i : Fin N, ‖H (lam i)‖) ≤ ∏ _ : Fin N, CH := by
          gcongr with i
          exact hH_bound (lam i)
      _ = CH ^ N := by simp
  obtain ⟨CF, hCF⟩ := hF_bound
  have hint_tot : Integrable (fun lam : Fin N → ℂ ↦ (∏ i : Fin N, H (lam i)) * F lam)
      (ginibreMeasure N) := by
    refine Integrable.of_bound (hprod_meas.mul hF_meas).aestronglyMeasurable
      (CH ^ N * max 0 CF) (Filter.Eventually.of_forall fun lam ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hprod_bound lam) ((hCF lam).trans (le_max_right 0 CF))
      (norm_nonneg _) (pow_nonneg (by positivity) N)
  have h_disj : Pairwise fun m₁ m₂ : ℕ ↦
      Disjoint (outerCountEvent N R m₁) (outerCountEvent N R m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro lam h1 h2
    rw [outerCountEvent_def, mem_ofPred_eq] at h1 h2
    exact hne (h1.symm.trans h2)
  have h_cover : (⋃ m ∈ Finset.range (N + 1), outerCountEvent N R m) = Set.univ := by
    ext lam
    simp only [mem_iUnion, Finset.mem_range, mem_univ, iff_true, outerCountEvent_def, mem_ofPred_eq]
    refine ⟨(Finset.univ.filter fun i : Fin N ↦ R < ‖lam i‖).card, ?_, rfl⟩
    have hle := Finset.card_filter_le Finset.univ (fun i : Fin N ↦ R < ‖lam i‖)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have huniv_int :
      (∫ lam : Fin N → ℂ, (∏ i : Fin N, H (lam i)) * F lam ∂(ginibreMeasure N)) =
      ∫ lam in (⋃ m ∈ Finset.range (N + 1), outerCountEvent N R m),
        (∏ i : Fin N, H (lam i)) * F lam ∂(ginibreMeasure N) := by
    rw [h_cover, setIntegral_univ]
  rw [huniv_int, integral_biUnion_finset (Finset.range (N + 1))
    (fun m _ ↦ measurableSet_outerCountEvent N R m)
    (fun m₁ _ m₂ _ hne ↦ h_disj hne)
    (fun m _ ↦ hint_tot.integrableOn)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  let E_null : Set (Fin N → ℂ) := ⋃ i : Fin N, {lam : Fin N → ℂ | ‖lam i‖ = R}
  have hEnull : (ginibreMeasure N) E_null = 0 := volume_pi_null_circle_event N R
  have hae : ∀ᵐ lam ∂((ginibreMeasure N).restrict (outerCountEvent N R m)),
      (∏ i : Fin N, H (lam i)) * F lam = t ^ m * F lam := by
    rw [ae_restrict_iff' (measurableSet_outerCountEvent N R m)]
    refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hEnull) fun lam hnot hmem ↦ ?_
    have hno_eq : ∀ i : Fin N, ‖lam i‖ ≠ R := by
      intro i heq
      apply hnot
      exact mem_iUnion.mpr ⟨i, heq⟩
    rw [prod_circleWeight_eq_pow_on_outerCountEvent R t hm_le hno_eq hmem]
  have hae' : ∀ᵐ lam ∂((ginibreMeasure N).restrict (outerCountEvent N R m)),
      (∏ i : Fin N, H (lam i)) * F lam = (fun lam ↦ t ^ m * F lam) lam := hae
  rw [integral_congr_ae hae', integral_const_mul]

/-- Factorial cancellation `(N!⁻¹ * (N - k)!) * #(Fin k ↪ Fin N) = 1`. -/
theorem choose_mul_factorial_cancel {N k : ℕ} (hk : k ≤ N) :
    (((N.factorial : ℝ)⁻¹ * ((N - k).factorial : ℝ) : ℝ) : ℂ) *
      (Fintype.card (Fin k ↪ Fin N) : ℂ) = 1 := by
  have hcard : Fintype.card (Fin k ↪ Fin N) = N.descFactorial k := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose N k
  have hchoose := Nat.choose_mul_factorial_mul_factorial hk
  have hmul : N.descFactorial k * (N - k).factorial = N.factorial := by
    rw [hdesc, mul_comm k.factorial (N.choose k), hchoose]
  have hfac_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [hcard, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_natCast, mul_assoc, ← Nat.cast_mul, mul_comm ((N - k).factorial), hmul,
    inv_mul_cancel₀ hfac_ne]

/-- Determinant scaling of a rank-`k` Gram matrix over a `k`-element subset `S`. -/
theorem det_weighted_rankOne_card_eq {N k : ℕ} (S : SubsetOfCard N k)
    (w : Fin N → ℂ) (u v : Fin k → Fin N → ℂ) :
    (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S.1, w j * u a j * v b j).det =
      (∏ j ∈ S.1, w j) * (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S.1, u a j * v b j).det := by
  let S0 : Finset (Fin N) := S.1
  let eS : Fin k ≃ S0 := (Finset.equivFinOfCardEq S.2).symm
  let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a r : Fin k ↦ u a (eS r).1
  let B : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r b : Fin k ↦ v b (eS r).1
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun r : Fin k ↦ w (eS r).1
  have hM1 : (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S0, w j * u a j * v b j) = A * (D * B) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, A, D, B]
    rw [← Finset.sum_coe_sort S0]
    refine (Fintype.sum_bijective eS eS.bijective _ _ fun r ↦ ?_).symm
    ring
  have hM2 : (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S0, u a j * v b j) = A * B := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_apply, A, B]
    rw [← Finset.sum_coe_sort S0]
    exact (Fintype.sum_bijective eS eS.bijective _ _ fun r ↦ rfl).symm
  have hD : D.det = ∏ j ∈ S0, w j := by
    rw [Matrix.det_diagonal]
    rw [← Finset.prod_coe_sort S0]
    exact Fintype.prod_bijective eS eS.bijective _ _ fun r ↦ rfl
  change (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S0, w j * u a j * v b j).det =
    (∏ j ∈ S0, w j) * (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S0, u a j * v b j).det
  simp only [hM1, hM2, Matrix.det_mul, hD]
  ring

/-- Fiberwise decomposition of a sum over all `U : Finset (Fin N)` by cardinality `m ≤ N`. -/
theorem sum_finset_eq_sum_range_subsetOfCard {N : ℕ} (G : Finset (Fin N) → ℂ) :
    (∑ U : Finset (Fin N), G U) =
      ∑ m ∈ Finset.range (N + 1), ∑ U : SubsetOfCard N m, G U.1 := by
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin N)))) (t := Finset.range (N + 1))
    (g := Finset.card) (f := G) fun U _ ↦ by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le ((Finset.card_le_univ U).trans_eq (Fintype.card_fin N))
  rw [← hpart]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_coe_sort]
  let e : {U // U ∈ Finset.univ.filter fun U : Finset (Fin N) ↦ U.card = m} ≃
      SubsetOfCard N m :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  exact Fintype.sum_bijective e e.bijective _ _ fun _ ↦ rfl

/-- Integrability of `f(x) * detCorrelation (subsetRegionKernel N R isOuter S.1) x` for any
bounded measurable `f : (Fin k → ℂ) → ℂ`. -/
theorem integrable_f_mul_detCorrelation_subset {N k : ℕ} (hN : 0 < N)
    {R : ℝ} (hR : 0 < R) (isOuter : Bool) (S : SubsetOfCard N k)
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x : Fin k → ℂ ↦
      f x * detCorrelation (subsetRegionKernel N R isOuter S.1) x) := by
  classical
  obtain ⟨Cf, hCf⟩ := hf_bound
  let reg : ℂ → Prop := fun z ↦ if isOuter then R < ‖z‖ else ‖z‖ < R
  let S_reg : Set (Fin k → ℂ) := {x : Fin k → ℂ | ∀ a : Fin k, reg (x a)}
  have hset : MeasurableSet S_reg := by
    have heq : S_reg = Set.pi Set.univ fun _ : Fin k ↦ {z : ℂ | reg z} := by
      ext x; simp [S_reg]
    rw [heq]
    refine MeasurableSet.pi Set.countable_univ fun _ _ ↦ ?_
    cases isOuter
    · exact measurableSet_lt continuous_norm.measurable measurable_const
    · exact measurableSet_lt measurable_const continuous_norm.measurable
  let cMode : Fin N → ℝ := fun j ↦
    if isOuter then Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)
    else 1 - Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)
  let S0 : Finset (Fin N) := S.1
  let H_S : (Fin k → ℂ) → ℂ := fun x ↦
    ∑ ρ : Equiv.Perm (Fin k), ∑ u : Fin k → S0,
      ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
        (∏ a : Fin k, Complex.ofReal (Real.sqrt (cMode (u a).1))⁻¹) ^ 2 *
        (f x * ∏ a : Fin k, ginibreBasis N (u (ρ⁻¹ a)).1.1 (x a) *
          starRingEnd ℂ (ginibreBasis N (u a).1.1 (x a)))
  have hdet_eq :
      (fun x : Fin k → ℂ ↦
        f x * detCorrelation (subsetRegionKernel N R isOuter S0) x) =
      S_reg.indicator H_S := by
    ext x
    by_cases hx : ∀ a : Fin k, reg (x a)
    · have hxS : x ∈ S_reg := hx
      rw [indicator_of_mem hxS, detCorrelation_def, detKernelMatrix_def, Matrix.det_apply,
        Finset.mul_sum]
      dsimp [H_S]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      let mode : ℕ → ℂ → ℂ := fun j z ↦
        if isOuter then ginibreOuterMode N j R z else ginibreInnerMode N j R z
      have hker_mat :
          (∏ i : Fin k, subsetRegionKernel N R isOuter S0 (x (ρ i)) (x i)) =
          ∏ i : Fin k, ∑ j : S0, mode j.1.1 (x (ρ i)) * starRingEnd ℂ (mode j.1.1 (x i)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hxi := hx (ρ i)
        have hxj := hx i
        dsimp [reg] at hxi hxj
        cases isOuter
        · simp only [Bool.false_eq_true, ↓reduceIte] at hxi hxj
          rw [subsetRegionKernel_eq]
          simp only [Bool.false_eq_true, ↓reduceIte, hxi, hxj, and_self, mode]
          exact (Finset.sum_attach S0 _).symm
        · simp only [↓reduceIte] at hxi hxj
          rw [subsetRegionKernel_eq]
          simp only [↓reduceIte, hxi, hxj, and_self, mode]
          exact (Finset.sum_attach S0 _).symm
      rw [hker_mat, Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hmode : ∀ i : Fin k,
          mode (u i).1.1 (x (ρ i)) * starRingEnd ℂ (mode (u i).1.1 (x i)) =
          (Complex.ofReal (Real.sqrt (cMode (u i).1))⁻¹) ^ 2 *
            (ginibreBasis N (u i).1.1 (x (ρ i)) *
              starRingEnd ℂ (ginibreBasis N (u i).1.1 (x i))) := by
        intro i
        cases isOuter
        · dsimp [mode, cMode]
          rw [ginibreInnerMode_eq_smul_ginibreBasis hN (u i).1.1 hR,
            ginibreInnerMode_eq_smul_ginibreBasis hN (u i).1.1 hR, map_mul, Complex.conj_ofReal]
          ring
        · dsimp [mode, cMode]
          rw [ginibreOuterMode_eq_smul_ginibreBasis hN (u i).1.1 hR,
            ginibreOuterMode_eq_smul_ginibreBasis hN (u i).1.1 hR, map_mul, Complex.conj_ofReal]
          ring
      simp_rw [hmode, Finset.prod_mul_distrib]
      have hperm_u :
          (∏ i : Fin k, ginibreBasis N (u i).1.1 (x (ρ i))) =
            ∏ i : Fin k, ginibreBasis N (u (ρ⁻¹ i)).1.1 (x i) := by
        have h0 := (Equiv.prod_comp ρ
          (fun i : Fin k ↦ ginibreBasis N (u (ρ⁻¹ i)).1.1 (x i))).symm
        rw [h0]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [Equiv.Perm.inv_def]
      rw [hperm_u, ← Finset.prod_pow]
      simp only [Equiv.Perm.inv_def]
      ring
    · have hxS : x ∉ S_reg := hx
      rw [indicator_of_notMem hxS]
      push Not at hx
      obtain ⟨b₀, hb₀⟩ := hx
      have hdet0 : detCorrelation (subsetRegionKernel N R isOuter S0) x = 0 := by
        rw [detCorrelation_def, detKernelMatrix_def]
        refine Matrix.det_eq_zero_of_row_eq_zero b₀ fun c ↦ ?_
        cases isOuter
        · simp only [reg, Bool.false_eq_true, ↓reduceIte] at hb₀
          simp [subsetRegionKernel_eq, hb₀]
        · simp only [reg, ↓reduceIte] at hb₀
          simp [subsetRegionKernel_eq, hb₀]
      rw [hdet0, mul_zero]
  change Integrable (fun x : Fin k → ℂ ↦
    f x * detCorrelation (subsetRegionKernel N R isOuter S0) x)
  rw [hdet_eq]
  refine Integrable.indicator ?_ hset
  dsimp [H_S]
  refine integrable_finsetSum _ fun ρ _ ↦ integrable_finsetSum _ fun u _ ↦ ?_
  refine Integrable.const_mul ?_ _
  have hprod : Integrable (fun x : Fin k → ℂ ↦
      ∏ a : Fin k, ginibreBasis N (u (ρ⁻¹ a)).1.1 (x a) *
        starRingEnd ℂ (ginibreBasis N (u a).1.1 (x a))) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod (𝕜 := ℂ)
      (μ := fun _ : Fin k ↦ (volume : Measure ℂ))
      (f := fun (a : Fin k) (z : ℂ) ↦
        ginibreBasis N (u (ρ⁻¹ a)).1.1 z * starRingEnd ℂ (ginibreBasis N (u a).1.1 z))
      fun a ↦ integrable_ginibreBasis_mul_conj hN (u (ρ⁻¹ a)).1.1 (u a).1.1
  exact hprod.bdd_mul hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall hCf)

/-- Cauchy–Binet decomposition of a subset-kernel determinantal expectation over `k`-subsets of
`W`. -/
theorem sum_subset_detSumExpectation_eq {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    {R : ℝ} (hR : 0 < R) (isOuter : Bool) (W : Finset (Fin N))
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    (∑ S : SubsetOfCard N k,
      if S.1 ⊆ W then
        detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter S.1) f
      else 0) =
    detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter W) f := by
  let reg : ℂ → Prop := fun z ↦ if isOuter then R < ‖z‖ else ‖z‖ < R
  let mode : ℕ → ℂ → ℂ := fun j z ↦
    if isOuter then ginibreOuterMode N j R z else ginibreInnerMode N j R z
  have hpt : ∀ x : Fin k → ℂ,
      (∑ S : SubsetOfCard N k,
        if S.1 ⊆ W then f x * detCorrelation (subsetRegionKernel N R isOuter S.1) x else 0) =
      f x * detCorrelation (subsetRegionKernel N R isOuter W) x := by
    intro x
    by_cases hx : ∀ a : Fin k, reg (x a)
    · have hker_S : ∀ S : SubsetOfCard N k,
          detCorrelation (subsetRegionKernel N R isOuter S.1) x =
          (Matrix.of fun a b : Fin k ↦
            ∑ j ∈ S.1, mode j.1 (x a) * starRingEnd ℂ (mode j.1 (x b))).det := fun S ↦ by
        rw [detCorrelation_def, detKernelMatrix_def]
        congr 1; ext a b
        have hxa := hx a
        have hxb := hx b
        dsimp [reg] at hxa hxb
        cases isOuter
        · simp only [Bool.false_eq_true, ↓reduceIte] at hxa hxb
          rw [Matrix.of_apply, Matrix.of_apply, subsetRegionKernel_eq]
          simp only [Bool.false_eq_true, ↓reduceIte, hxa, hxb, and_self, mode]
        · simp only [↓reduceIte] at hxa hxb
          rw [Matrix.of_apply, Matrix.of_apply, subsetRegionKernel_eq]
          simp only [↓reduceIte, hxa, hxb, and_self, mode]
      have hker_W :
          detCorrelation (subsetRegionKernel N R isOuter W) x =
          (Matrix.of fun a b : Fin k ↦
            ∑ j ∈ W, mode j.1 (x a) * starRingEnd ℂ (mode j.1 (x b))).det := by
        rw [detCorrelation_def, detKernelMatrix_def]
        congr 1; ext a b
        have hxa := hx a
        have hxb := hx b
        dsimp [reg] at hxa hxb
        cases isOuter
        · simp only [Bool.false_eq_true, ↓reduceIte] at hxa hxb
          rw [Matrix.of_apply, Matrix.of_apply, subsetRegionKernel_eq]
          simp only [Bool.false_eq_true, ↓reduceIte, hxa, hxb, and_self, mode]
        · simp only [↓reduceIte] at hxa hxb
          rw [Matrix.of_apply, Matrix.of_apply, subsetRegionKernel_eq]
          simp only [↓reduceIte, hxa, hxb, and_self, mode]
      have hcb := sum_det_subset_eq_det hk
        (fun a (j : Fin N) ↦ mode j.1 (x a))
        (fun b (j : Fin N) ↦ starRingEnd ℂ (mode j.1 (x b))) W
      calc (∑ S : SubsetOfCard N k,
            if S.1 ⊆ W then f x * detCorrelation (subsetRegionKernel N R isOuter S.1) x else 0)
          = f x * ∑ S : SubsetOfCard N k,
              if S.1 ⊆ W then detCorrelation (subsetRegionKernel N R isOuter S.1) x else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              by_cases hSW : S.1 ⊆ W <;> simp [hSW]
        _ = f x * ∑ S : SubsetOfCard N k,
              if S.1 ⊆ W then
                (Matrix.of fun a b : Fin k ↦
                  ∑ j ∈ S.1, mode j.1 (x a) * starRingEnd ℂ (mode j.1 (x b))).det
              else 0 := by
              congr 1
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              by_cases hSW : S.1 ⊆ W
              · simp only [hSW, ↓reduceIte, hker_S S]
              · simp only [hSW, ↓reduceIte]
        _ = f x * (Matrix.of fun a b : Fin k ↦
              ∑ j ∈ W, mode j.1 (x a) * starRingEnd ℂ (mode j.1 (x b))).det := by
              rw [hcb]
        _ = f x * detCorrelation (subsetRegionKernel N R isOuter W) x := by
              rw [← hker_W]
    · push Not at hx
      obtain ⟨b₀, hb₀⟩ := hx
      have hdetW0 : detCorrelation (subsetRegionKernel N R isOuter W) x = 0 := by
        rw [detCorrelation_def, detKernelMatrix_def]
        refine Matrix.det_eq_zero_of_row_eq_zero b₀ fun c ↦ ?_
        cases isOuter
        · simp only [reg, Bool.false_eq_true, ↓reduceIte] at hb₀
          simp [subsetRegionKernel_eq, hb₀]
        · simp only [reg, ↓reduceIte] at hb₀
          simp [subsetRegionKernel_eq, hb₀]
      rw [hdetW0, mul_zero]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hSW : S.1 ⊆ W
      · have hdetS0 : detCorrelation (subsetRegionKernel N R isOuter S.1) x = 0 := by
          rw [detCorrelation_def, detKernelMatrix_def]
          refine Matrix.det_eq_zero_of_row_eq_zero b₀ fun c ↦ ?_
          cases isOuter
          · simp only [reg, Bool.false_eq_true, ↓reduceIte] at hb₀
            simp [subsetRegionKernel_eq, hb₀]
          · simp only [reg, ↓reduceIte] at hb₀
            simp [subsetRegionKernel_eq, hb₀]
        simp only [hSW, ↓reduceIte, hdetS0, mul_zero]
      · simp only [hSW, ↓reduceIte]
  simp only [detSumExpectation_def, ← MeasureTheory.volume_pi]
  have hint : ∀ S : SubsetOfCard N k,
      Integrable (fun x : Fin k → ℂ ↦
        if S.1 ⊆ W then f x * detCorrelation (subsetRegionKernel N R isOuter S.1) x else 0) := by
    intro S
    by_cases hSW : S.1 ⊆ W
    · simp only [hSW, ↓reduceIte]
      exact integrable_f_mul_detCorrelation_subset hN hR isOuter S hf_meas hf_bound
    · simp only [hSW, ↓reduceIte]
      exact integrable_zero (Fin k → ℂ) ℂ MeasureTheory.volume
  have hsum_int :
      (∑ S : SubsetOfCard N k,
        if S.1 ⊆ W then
          ∫ x : Fin k → ℂ, f x * detCorrelation (subsetRegionKernel N R isOuter S.1) x
        else 0) =
      ∑ S : SubsetOfCard N k,
        ∫ x : Fin k → ℂ,
          (if S.1 ⊆ W then f x * detCorrelation (subsetRegionKernel N R isOuter S.1) x
            else 0) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hSW : S.1 ⊆ W <;> simp [hSW]
  rw [hsum_int, ← integral_finsetSum _ fun S _ ↦ hint S]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact hpt x

end

end Papers.arxiv_2511_12654
