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

public import Papers.arxiv_2511_12654.MixtureDecompositions

/-!
# Conditioned Subset Probabilities and Conditioned Mixture Decompositions

This module proves the exact formula for the probability of observing $m$ eigenvalues outside the
disk of radius $R$ in the complex Ginibre ensemble $\mathcal{G}_N$ (in particular the $m = N$ hole
factor specialization matching Equation (3.3)), together with the conditioned determinantal mixture
decompositions outside and inside the disk (Propositions 2.2 and 2.3, Equations (2.5)–(2.7)) of
Offer Kopelevitch, *The Ginibre Ensemble Conditioned on an Overcrowding Event* (`arXiv:2511.12654`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Real Topology

namespace Papers.arxiv_2511_12654

public section

/-! ### 1. Null-Set Boundary Lemma and Exact Outer-Count Probability -/

/-- Circles `{z : ℂ | ‖z‖ = R}` have two-dimensional Lebesgue measure zero. -/
theorem volume_norm_eq_zero (R : ℝ) :
    (volume : Measure ℂ) {z : ℂ | ‖z‖ = R} = 0 := by
  by_cases hR : R ≤ 0
  · rcases lt_or_eq_of_le hR with hlt | rfl
    · have hemp : {z : ℂ | ‖z‖ = R} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        linarith [norm_nonneg z]
      rw [hemp, measure_empty]
    · have hsing : {z : ℂ | ‖z‖ = (0 : ℝ)} = {0} := by
        ext z; simp [norm_eq_zero]
      rw [hsing, measure_singleton]
  push Not at hR
  let f : ℂ → ℂ := fun z ↦ ginibreBasis 1 0 z * starRingEnd ℂ (ginibreBasis 1 0 z)
  have hf_int : Integrable f := integrable_ginibreBasis_mul_conj (by norm_num : 0 < 1) 0 0
  have hS_out : MeasurableSet {z : ℂ | R < ‖z‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hS_in : MeasurableSet {z : ℂ | ‖z‖ < R} :=
    measurableSet_lt continuous_norm.measurable measurable_const
  have hS_eq : MeasurableSet {z : ℂ | ‖z‖ = R} :=
    measurableSet_eq_fun continuous_norm.measurable measurable_const
  have h_union : {z : ℂ | R < ‖z‖} ∪ ({z : ℂ | ‖z‖ < R} ∪ {z : ℂ | ‖z‖ = R}) = univ := by
    ext z
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    rcases lt_trichotomy ‖z‖ R with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
    · exact Or.inl h3
  have h_disj₁ : Disjoint {z : ℂ | R < ‖z‖} ({z : ℂ | ‖z‖ < R} ∪ {z : ℂ | ‖z‖ = R}) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [mem_union, mem_ofPred_eq] at hz1 hz2
    rcases hz2 with hz2 | hz2 <;> linarith
  have h_disj₂ : Disjoint {z : ℂ | ‖z‖ < R} {z : ℂ | ‖z‖ = R} := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [mem_ofPred_eq] at hz1 hz2
    linarith
  have h_split : (∫ z : ℂ, f z) =
      (∫ z in {z : ℂ | R < ‖z‖}, f z) +
        ((∫ z in {z : ℂ | ‖z‖ < R}, f z) + (∫ z in {z : ℂ | ‖z‖ = R}, f z)) := by
    rw [← setIntegral_union h_disj₂ hS_eq hf_int.integrableOn hf_int.integrableOn,
      ← setIntegral_union h_disj₁ (hS_in.union hS_eq) hf_int.integrableOn hf_int.integrableOn,
      h_union, setIntegral_univ]
  have h_tot := integral_ginibreBasis_mul_conj (by norm_num : 1 ≤ 1) 0 0
  have h_out := integral_ginibreBasis_outer_mul_conj (by norm_num : 1 ≤ 1) 0 0 hR.le
  have h_in := integral_ginibreBasis_inner_mul_conj (by norm_num : 1 ≤ 1) 0 0 hR
  simp only [↓reduceIte, Nat.cast_zero, zero_add, Nat.cast_one] at h_tot h_out h_in
  change (∫ z : ℂ, f z) = 1 at h_tot
  change (∫ z in {z : ℂ | R < ‖z‖}, f z) =
    Complex.ofReal (Real.regularizedUpperGamma 1 (1 * R ^ 2)) at h_out
  change (∫ z in {z : ℂ | ‖z‖ < R}, f z) =
    Complex.ofReal (1 - Real.regularizedUpperGamma 1 (1 * R ^ 2)) at h_in
  have h_eq_zero : (∫ z in {z : ℂ | ‖z‖ = R}, f z) = 0 := by
    rw [h_tot, h_out, h_in, Complex.ofReal_sub, Complex.ofReal_one] at h_split
    linear_combination -h_split
  let c₀ : ℝ := (1 / Real.pi) * Real.exp (-R ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have h_on_eq : EqOn f (fun _ ↦ Complex.ofReal c₀) {z : ℂ | ‖z‖ = R} := by
    intro z hz
    simp only [mem_ofPred_eq] at hz
    dsimp [f, c₀]
    rw [ginibreBasis_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.norm_mul, Complex.norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, hz]
    simp only [Nat.cast_one, pow_zero, norm_one, mul_one, mul_pow, Nat.factorial_zero,
      zero_add, pow_one, one_div]
    rw [Real.sq_sqrt (by positivity)]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 2
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im]
    ring
  rw [setIntegral_congr_fun hS_eq h_on_eq, setIntegral_const, Complex.real_smul] at h_eq_zero
  have h_real_zero : ((volume : Measure ℂ).real {z : ℂ | ‖z‖ = R}) * c₀ = 0 := by
    have hre := congrArg Complex.re h_eq_zero
    simpa using hre
  have h_vol_real_zero : (volume : Measure ℂ).real {z : ℂ | ‖z‖ = R} = 0 :=
    (mul_eq_zero.mp h_real_zero).resolve_right hc₀_pos.ne'
  have h_sub_ball : {z : ℂ | ‖z‖ = R} ⊆ Metric.closedBall (0 : ℂ) R := by
    intro z hz
    simp only [mem_ofPred_eq] at hz
    simp [Metric.mem_closedBall, dist_zero_right, hz]
  have h_fin : (volume : Measure ℂ) {z : ℂ | ‖z‖ = R} < ⊤ :=
    lt_of_le_of_lt (measure_mono h_sub_ball) measure_closedBall_lt_top
  simp only [Measure.real, ENNReal.toReal_eq_zero_iff, h_fin.ne, or_false] at h_vol_real_zero
  exact h_vol_real_zero

/-- Event where the coordinates indexed by `J` lie outside `D(0, R)` and the remaining
coordinates lie strictly inside `D(0, R)`. -/
def exactOuterSlotEvent (N : ℕ) (R : ℝ) (J : Finset (Fin N)) : Set (Fin N → ℂ) :=
  {lam | (∀ i ∈ J, R < ‖lam i‖) ∧ (∀ i ∈ Finset.univ \ J, ‖lam i‖ < R)}

/-- `exactOuterSlotEvent N R J` is Borel measurable. -/
theorem measurableSet_exactOuterSlotEvent (N : ℕ) (R : ℝ) (J : Finset (Fin N)) :
    MeasurableSet (exactOuterSlotEvent N R J) := by
  have heq : exactOuterSlotEvent N R J =
      Set.pi Set.univ fun i : Fin N ↦
        if i ∈ J then {z : ℂ | R < ‖z‖} else {z : ℂ | ‖z‖ < R} := by
    ext lam
    simp only [exactOuterSlotEvent, mem_ofPred_eq, mem_pi, mem_univ, forall_true_left,
      Finset.mem_sdiff]
    constructor
    · intro h i
      by_cases hi : i ∈ J
      · simp only [hi, ↓reduceIte, mem_ofPred_eq]; exact h.1 i hi
      · simp only [hi, ↓reduceIte, mem_ofPred_eq]; exact h.2 i ⟨Finset.mem_univ _, hi⟩
    · intro h
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have := h i; simp only [hi, ↓reduceIte, mem_ofPred_eq] at this; exact this
      · have := h i; simp only [hi.2, ↓reduceIte, mem_ofPred_eq] at this; exact this
  rw [heq]
  refine MeasurableSet.pi Set.countable_univ fun i _ ↦ ?_
  split_ifs
  · exact measurableSet_lt measurable_const continuous_norm.measurable
  · exact measurableSet_lt continuous_norm.measurable measurable_const

/-- `outerCountEvent N R m` is Borel measurable. -/
theorem measurableSet_outerCountEvent (N : ℕ) (R : ℝ) (m : ℕ) :
    MeasurableSet (outerCountEvent N R m) := by
  rw [outerCountEvent_def]
  have hmeas : Measurable (fun lam : Fin N → ℂ ↦
      ∑ i : Fin N, if R < ‖lam i‖ then (1 : ℕ) else 0) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Measurable.ite
      (measurableSet_lt measurable_const (continuous_norm.measurable.comp (measurable_pi_apply i)))
      measurable_const measurable_const
  have heq : {lam : Fin N → ℂ | (Finset.univ.filter (fun i : Fin N ↦ R < ‖lam i‖)).card = m} =
      {lam : Fin N → ℂ | (∑ i : Fin N, if R < ‖lam i‖ then (1 : ℕ) else 0) = m} := by
    ext lam
    simp only [mem_ofPred_eq, Finset.card_filter]
  rw [heq]
  exact measurableSet_eq_fun hmeas measurable_const

private lemma sum_perm_factor_ortho_full {N : ℕ} (G : Fin N → Fin N → ℂ)
    (hG : ∀ j₁ j₂ : Fin N, G j₁ j₂ = if j₁ = j₂ then G j₁ j₁ else 0) :
    (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i : Fin N, G (σ i) (τ i)) =
    ((N.factorial : ℕ) : ℂ) * ∏ j : Fin N, G j j := by
  classical
  have h := sum_perm_factor_emb_ortho (Fin.castLEEmb (Nat.zero_le N)) G hG
    (fun _ _ ↦ (1 : ℂ)) (fun _ _ ↦ (1 : ℂ)) ∅
  simp only [Nat.sub_zero, Finset.univ_eq_empty, Finset.image_empty, Finset.compl_empty,
    Finset.prod_empty, Finset.inter_empty, Finset.sum_empty, Matrix.det_isEmpty, mul_one] at h
  have hcard : Fintype.card (SubsetOfCard N 0) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨∅, Finset.card_empty⟩, fun S ↦ Subtype.ext (Finset.card_eq_zero.mp S.2)⟩
  have hS : ∀ S : SubsetOfCard N 0, S.1 = ∅ := fun S ↦ Finset.card_eq_zero.mp S.2
  simp_rw [hS, Finset.sdiff_empty] at h
  simpa [Finset.sum_const, hcard] using h

/-- Summing a subset-diagonal product over all permutations `σ : Equiv.Perm (Fin N)` collapses
to `(#J)! * (N - #J)!` times the sum over all subsets `S` of cardinality `#J`. -/
theorem sum_perm_diag_prod {N : ℕ} (J : Finset (Fin N)) (a b : Fin N → ℂ) :
    (∑ σ : Equiv.Perm (Fin N),
      (∏ i ∈ J, a (σ i)) * (∏ i ∈ Finset.univ \ J, b (σ i))) =
    ((J.card.factorial * (N - J.card).factorial : ℕ) : ℂ) *
      ∑ S : SubsetOfCard N J.card,
        (∏ j ∈ S.1, a j) * (∏ j ∈ Finset.univ \ S.1, b j) := by
  classical
  let toSub : Equiv.Perm (Fin N) → SubsetOfCard N J.card := fun σ ↦
    ⟨J.image σ, Finset.card_image_of_injective J σ.injective⟩
  have hpart := Finset.sum_fiberwise_eq_sum_filter
    (Finset.univ : Finset (Equiv.Perm (Fin N)))
    (Finset.univ : Finset (SubsetOfCard N J.card))
    toSub
    (fun σ : Equiv.Perm (Fin N) ↦
      (∏ i ∈ J, a (σ i)) * (∏ i ∈ Finset.univ \ J, b (σ i)))
  have hpart' :
      (∑ σ : Equiv.Perm (Fin N),
        (∏ i ∈ J, a (σ i)) * (∏ i ∈ Finset.univ \ J, b (σ i))) =
      ∑ S : SubsetOfCard N J.card,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ toSub σ = S),
          (∏ i ∈ J, a (σ i)) * (∏ i ∈ Finset.univ \ J, b (σ i)) := by
    rw [hpart]
    exact Finset.sum_congr (Finset.filter_true_of_mem fun _ _ ↦ Finset.mem_univ _).symm
      (fun _ _ ↦ rfl)
  rw [hpart', Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ toSub σ = S),
      (∏ i ∈ J, a (σ i)) * (∏ i ∈ Finset.univ \ J, b (σ i)) =
        (∏ j ∈ S.1, a j) * (∏ j ∈ Finset.univ \ S.1, b j) := by
    intro σ hσ
    have him : J.image σ = S.1 := congrArg Subtype.val (Finset.mem_filter.mp hσ).2
    have hcompl : (Finset.univ \ J).image σ = Finset.univ \ S.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hiJ, rfl⟩
        rw [← him, Finset.mem_image]
        rintro ⟨i', hi'J, heq⟩
        exact hiJ (σ.injective heq ▸ hi'J)
      · intro hxS
        refine ⟨σ.symm x, fun hmem ↦ hxS ?_, σ.apply_symm_apply x⟩
        rw [← him]
        exact Finset.mem_image.mpr ⟨σ.symm x, hmem, σ.apply_symm_apply x⟩
    rw [← Finset.prod_image (fun _ _ _ _ h ↦ σ.injective h), him,
      ← Finset.prod_image (fun _ _ _ _ h ↦ σ.injective h), hcompl]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  let eJ : Fin J.card ≃ J := (Finset.equivFinOfCardEq rfl).symm
  let ιJ : Fin J.card ↪ Fin N := ⟨fun r ↦ (eJ r).1, fun r₁ r₂ h ↦ eJ.injective (Subtype.ext h)⟩
  let eS : Fin J.card ≃ S.1 := (Finset.equivFinOfCardEq S.2).symm
  let uS : Fin J.card ↪ Fin N := ⟨fun r ↦ (eS r).1, fun r₁ r₂ h ↦ eS.injective (Subtype.ext h)⟩
  have hfib_card :
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ toSub σ = S).card : ℂ) =
      ((J.card.factorial * (N - J.card).factorial : ℕ) : ℂ) := by
    have hbij :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ toSub σ = S).card =
        ∑ τ : Equiv.Perm (Fin J.card),
          Fintype.card {σ : Equiv.Perm (Fin N) // ∀ r : Fin J.card, σ (ιJ r) = uS (τ r)} := by
      have him_J : Finset.univ.image ιJ = J := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ (eJ r).2, fun hx ↦ ⟨eJ.symm ⟨x, hx⟩, ?_⟩⟩
        exact congrArg Subtype.val (eJ.apply_symm_apply ⟨x, hx⟩)
      have him_S : Finset.univ.image uS = S.1 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ (eS r).2, fun hx ↦ ⟨eS.symm ⟨x, hx⟩, ?_⟩⟩
        exact congrArg Subtype.val (eS.apply_symm_apply ⟨x, hx⟩)
      let toPerm : {σ : Equiv.Perm (Fin N) // toSub σ = S} → Equiv.Perm (Fin J.card) :=
        fun σ ↦ Equiv.ofBijective
          (fun r ↦ eS.symm ⟨σ.1 (ιJ r), by
            have := congrArg Subtype.val σ.2
            rw [← this]
            exact Finset.mem_image.mpr ⟨ιJ r, (eJ r).2, rfl⟩⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun r₁ r₂ h ↦ by
              have h1 := congrArg Subtype.val (eS.symm.injective h)
              exact ιJ.injective (σ.1.injective h1), rfl⟩)
      rw [← Fintype.card_coe,
        Fintype.card_congr (Equiv.subtypeEquivRight fun σ ↦
          Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))),
        ← Fintype.card_congr (Equiv.sigmaFiberEquiv toPerm), Fintype.card_sigma]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      refine Fintype.card_congr
        { toFun := fun σ ↦ ⟨σ.1.1, fun r ↦ by
            have h1 : (eS (toPerm σ r)).1 = (eS (τ r)).1 :=
              congrArg (fun ρ : Equiv.Perm (Fin J.card) ↦ (eS (ρ r)).1) σ.2
            change (eS (eS.symm ⟨σ.1.1 (ιJ r), _⟩)).1 = (eS (τ r)).1 at h1
            rw [eS.apply_symm_apply] at h1
            exact h1⟩
          invFun := fun σ ↦ ⟨⟨σ.1, Subtype.ext (by
            calc (toSub σ.1).1 = J.image σ.1 := rfl
              _ = (Finset.univ.image ιJ).image σ.1 := by rw [him_J]
              _ = Finset.univ.image (fun r ↦ σ.1 (ιJ r)) := Finset.image_image
              _ = Finset.univ.image (fun r ↦ uS (τ r)) :=
                  Finset.image_congr fun r _ ↦ σ.2 r
              _ = (Finset.univ.image τ).image uS := Finset.image_image.symm
              _ = Finset.univ.image uS := by
                  congr 1; ext x; simp
              _ = S.1 := him_S)⟩, by
            ext r
            apply congrArg Fin.val
            apply eS.injective
            apply Subtype.ext
            change (eS (eS.symm ⟨σ.1 (ιJ r), _⟩)).1 = (eS (τ r)).1
            rw [eS.apply_symm_apply]
            exact σ.2 r⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hconst : ∀ τ : Equiv.Perm (Fin J.card),
        Fintype.card {σ : Equiv.Perm (Fin N) // ∀ r : Fin J.card, σ (ιJ r) = uS (τ r)} =
        (N - J.card).factorial := fun τ ↦
      card_perm_extending_emb ιJ (Function.Embedding.trans τ.toEmbedding uS)
        (uS.injective.comp τ.injective)
    rw [hbij, Finset.sum_congr rfl (fun τ _ ↦ hconst τ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  exact hfib_card

private lemma integrable_prod_w_ginibreBasis' {N : ℕ} (hN : 0 < N)
    (w : Fin N → ℂ → ℂ) (hw_meas : ∀ i, Measurable (w i))
    (hw_bound : ∃ C : ℝ, ∀ i z, ‖w i z‖ ≤ C) (σ τ : Equiv.Perm (Fin N)) :
    Integrable (fun lam : Fin N → ℂ ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i : Fin N, w i (lam i) * ginibreBasis N (σ i).1 (lam i) *
          starRingEnd ℂ (ginibreBasis N (τ i).1 (lam i))) := by
  obtain ⟨C, hC⟩ := hw_bound
  refine Integrable.const_mul ?_ _
  have hfac : ∀ i : Fin N,
      Integrable (fun z : ℂ ↦ w i z * ginibreBasis N (σ i).1 z *
        starRingEnd ℂ (ginibreBasis N (τ i).1 z)) := fun i ↦ by
    have h0 := (integrable_ginibreBasis_mul_conj hN (σ i).1 (τ i).1).bdd_mul
      (hw_meas i).aestronglyMeasurable (Filter.Eventually.of_forall (hC i))
    exact h0.congr (Filter.Eventually.of_forall fun z ↦ by dsimp; ring)
  exact (MeasureTheory.Integrable.fintype_prod hfac).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma integral_prod_mul_ginibreDensity' {N : ℕ} (hN : 0 < N)
    (w : Fin N → ℂ → ℂ) (hw_meas : ∀ i, Measurable (w i))
    (hw_bound : ∃ C : ℝ, ∀ i z, ‖w i z‖ ≤ C) :
    (∫ lam : Fin N → ℂ, (∏ i : Fin N, w i (lam i)) * (ginibreDensity N lam : ℂ)) =
      (((N.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin N, ∫ z : ℂ, w i z * ginibreBasis N (σ i).1 z *
              starRingEnd ℂ (ginibreBasis N (τ i).1 z) := by
  classical
  have hprod_int := integrable_prod_w_ginibreBasis' hN w hw_meas hw_bound
  have hcongr : (fun lam : Fin N → ℂ ↦
      (∏ i : Fin N, w i (lam i)) * (ginibreDensity N lam : ℂ)) =
      fun lam : Fin N → ℂ ↦ (((N.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin N, w i (lam i) * ginibreBasis N (σ i).1 (lam i) *
              starRingEnd ℂ (ginibreBasis N (τ i).1 (lam i)) := by
    ext lam
    rw [ginibreDensity_complex_eq_leibniz]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    have hmul_assoc :
        (∏ i : Fin N, w i (lam i)) *
          ((((N.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin N, ginibreBasis N (σ i).1 (lam i) *
                starRingEnd ℂ (ginibreBasis N (τ i).1 (lam i)))) =
        (((N.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ((∏ i : Fin N, w i (lam i)) *
              ∏ i : Fin N, ginibreBasis N (σ i).1 (lam i) *
                starRingEnd ℂ (ginibreBasis N (τ i).1 (lam i)))) := by ring
    rw [hmul_assoc, ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hcongr, integral_const_mul,
    integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hprod_int σ τ]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_finsetSum _ fun τ _ ↦ hprod_int σ τ]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  rw [MeasureTheory.volume_pi]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (fun i (z : ℂ) ↦ w i z * ginibreBasis N (σ i).1 z *
      starRingEnd ℂ (ginibreBasis N (τ i).1 z))

/-- Exact probability of `exactOuterSlotEvent N R J` under $\mathcal{G}_N$. -/
theorem ginibreMeasure_exactOuterSlotEvent {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    (J : Finset (Fin N)) :
    (ginibreMeasure N).real (exactOuterSlotEvent N R J) =
      ((Nat.choose N J.card : ℝ)⁻¹) *
        ∑ S : SubsetOfCard N J.card, subsetWeight N R S.1 := by
  classical
  let w : Fin N → ℂ → ℂ := fun i z ↦
    if i ∈ J then (if R < ‖z‖ then 1 else 0) else (if ‖z‖ < R then 1 else 0)
  have hw_meas : ∀ i, Measurable (w i) := fun i ↦ by
    dsimp [w]
    split_ifs
    · exact Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
        measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        measurable_const measurable_const
  have hw_bound : ∃ C : ℝ, ∀ i z, ‖w i z‖ ≤ C := ⟨1, fun i z ↦ by
    dsimp [w]; split_ifs <;> simp⟩
  have hind : (exactOuterSlotEvent N R J).indicator (fun lam : Fin N → ℂ ↦
      (ginibreDensity N lam : ℂ)) =
      fun lam ↦ (∏ i : Fin N, w i (lam i)) * (ginibreDensity N lam : ℂ) := by
    ext lam
    by_cases hlam : lam ∈ exactOuterSlotEvent N R J
    · rw [indicator_of_mem hlam]
      have hprod1 : (∏ i : Fin N, w i (lam i)) = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        dsimp [w]
        by_cases hi : i ∈ J
        · have hout := hlam.1 i hi
          simp [hi, hout]
        · have hin := hlam.2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
          simp [hi, hin]
      rw [hprod1, one_mul]
    · rw [indicator_of_notMem hlam]
      have hex : ∃ i : Fin N, w i (lam i) = 0 := by
        dsimp [exactOuterSlotEvent, mem_ofPred_eq] at hlam
        push Not at hlam
        by_cases h1 : ∀ i ∈ J, R < ‖lam i‖
        · obtain ⟨i, hi, hle⟩ := hlam h1
          have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
          exact ⟨i, by simp [w, hiJ, not_lt.mpr hle]⟩
        · push Not at h1
          obtain ⟨i, hiJ, hle⟩ := h1
          exact ⟨i, by simp [w, hiJ, not_lt.mpr hle]⟩
      obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, zero_mul]
  have h_int_c : (∫ lam in exactOuterSlotEvent N R J, (ginibreDensity N lam : ℂ)) =
      (((N.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ((J.card.factorial * (N - J.card).factorial : ℕ) : ℂ) *
          ∑ S : SubsetOfCard N J.card, Complex.ofReal (subsetWeight N R S.1) := by
    rw [← integral_indicator (measurableSet_exactOuterSlotEvent N R J), hind,
      integral_prod_mul_ginibreDensity' hN w hw_meas hw_bound]
    let a : Fin N → ℂ := fun j ↦
      Complex.ofReal (Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2))
    let b : Fin N → ℂ := fun j ↦
      Complex.ofReal (1 - Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2))
    have hdiag : ∀ σ τ : Equiv.Perm (Fin N),
        (∏ i : Fin N, ∫ z : ℂ, w i z * ginibreBasis N (σ i).1 z *
          starRingEnd ℂ (ginibreBasis N (τ i).1 z)) =
        if σ = τ then (∏ i ∈ J, a (σ i)) * (∏ i ∈ Finset.univ \ J, b (σ i)) else 0 := by
      intro σ τ
      by_cases hστ : σ = τ
      · subst hστ
        simp only [↓reduceIte]
        rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hw_eq : (fun z : ℂ ↦ w i z * ginibreBasis N (σ i).1 z *
              starRingEnd ℂ (ginibreBasis N (σ i).1 z)) =
              {z : ℂ | R < ‖z‖}.indicator
                (fun z ↦ ginibreBasis N (σ i).1 z * starRingEnd ℂ (ginibreBasis N (σ i).1 z)) := by
            ext z; by_cases hz : R < ‖z‖ <;> simp [w, hi, hz]
          rw [hw_eq,
            integral_indicator (measurableSet_lt measurable_const continuous_norm.measurable),
            integral_ginibreBasis_outer_mul_conj hN (σ i).1 (σ i).1 hR.le]
          simp [a]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
          have hw_eq : (fun z : ℂ ↦ w i z * ginibreBasis N (σ i).1 z *
              starRingEnd ℂ (ginibreBasis N (σ i).1 z)) =
              {z : ℂ | ‖z‖ < R}.indicator
                (fun z ↦ ginibreBasis N (σ i).1 z * starRingEnd ℂ (ginibreBasis N (σ i).1 z)) := by
            ext z; by_cases hz : ‖z‖ < R <;> simp [w, hiJ, hz]
          rw [hw_eq,
            integral_indicator (measurableSet_lt continuous_norm.measurable measurable_const),
            integral_ginibreBasis_inner_mul_conj hN (σ i).1 (σ i).1 hR]
          simp [b]
      · simp only [hστ, ↓reduceIte]
        have hex : ∃ i : Fin N, σ i ≠ τ i := by
          by_contra hall; push Not at hall; exact hστ (Equiv.ext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have hne : (σ i₀).1 ≠ (τ i₀).1 := Fin.val_ne_of_ne hi₀
        by_cases hiJ : i₀ ∈ J
        · have hw_eq : (fun z : ℂ ↦ w i₀ z * ginibreBasis N (σ i₀).1 z *
              starRingEnd ℂ (ginibreBasis N (τ i₀).1 z)) =
              {z : ℂ | R < ‖z‖}.indicator
                (fun z ↦
                  ginibreBasis N (σ i₀).1 z * starRingEnd ℂ (ginibreBasis N (τ i₀).1 z)) := by
            ext z; by_cases hz : R < ‖z‖ <;> simp [w, hiJ, hz]
          rw [hw_eq,
            integral_indicator (measurableSet_lt measurable_const continuous_norm.measurable),
            integral_ginibreBasis_outer_mul_conj hN (σ i₀).1 (τ i₀).1 hR.le]
          simp [hne]
        · have hw_eq : (fun z : ℂ ↦ w i₀ z * ginibreBasis N (σ i₀).1 z *
              starRingEnd ℂ (ginibreBasis N (τ i₀).1 z)) =
              {z : ℂ | ‖z‖ < R}.indicator
                (fun z ↦
                  ginibreBasis N (σ i₀).1 z * starRingEnd ℂ (ginibreBasis N (τ i₀).1 z)) := by
            ext z; by_cases hz : ‖z‖ < R <;> simp [w, hiJ, hz]
          rw [hw_eq,
            integral_indicator (measurableSet_lt continuous_norm.measurable measurable_const),
            integral_ginibreBasis_inner_mul_conj hN (σ i₀).1 (τ i₀).1 hR]
          simp [hne]
    have hsum_diag :
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin N, ∫ z : ℂ, w i z * ginibreBasis N (σ i).1 z *
              starRingEnd ℂ (ginibreBasis N (τ i).1 z) =
        ∑ σ : Equiv.Perm (Fin N),
          (∏ i ∈ J, a (σ i)) * ∏ i ∈ Finset.univ \ J, b (σ i) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_eq_single σ
        (fun τ _ hne ↦ by simp [hdiag, hne.symm])
        (fun h ↦ absurd (Finset.mem_univ σ) h), hdiag]
      simp only [ite_true]
      have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [← mul_assoc, hsign, one_mul]
    rw [hsum_diag, sum_perm_diag_prod J a b, ← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [subsetWeight_def, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
  have h_real_eq : (ginibreMeasure N).real (exactOuterSlotEvent N R J) =
      (∫ lam in exactOuterSlotEvent N R J, ginibreDensity N lam) := by
    have h1 := setIntegral_ginibreMeasure_eq (measurableSet_exactOuterSlotEvent N R J)
      (fun _ : Fin N → ℂ ↦ (1 : ℝ))
    simpa [Measure.real, smul_eq_mul] using h1
  have hre : (∫ lam in exactOuterSlotEvent N R J, ginibreDensity N lam) =
      Complex.reCLM (∫ lam in exactOuterSlotEvent N R J, (ginibreDensity N lam : ℂ)) := by
    have h1 := Complex.reCLM.integral_comp_comm
      ((integrable_ginibreDensity hN).ofReal.integrableOn (s := exactOuterSlotEvent N R J))
    exact h1
  rw [h_real_eq, hre, h_int_c]
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero, Complex.natCast_re,
    Complex.natCast_im, Complex.re_sum]
  have hchoose : ((N.factorial : ℝ)⁻¹) * ((J.card.factorial * (N - J.card).factorial : ℕ) : ℝ) =
      (Nat.choose N J.card : ℝ)⁻¹ := by
    have hJle : J.card ≤ N := by simpa using J.card_le_univ
    have hmul := Nat.choose_mul_factorial_mul_factorial hJle
    have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hc_ne : (Nat.choose N J.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hJle).ne'
    have hcast : (Nat.choose N J.card : ℝ) *
        ((J.card.factorial * (N - J.card).factorial : ℕ) : ℝ) = (N.factorial : ℝ) := by
      exact_mod_cast (by linarith [hmul] :
        Nat.choose N J.card * (J.card.factorial * (N - J.card).factorial) = N.factorial)
    rw [inv_mul_eq_iff_eq_mul₀ hfac_ne, eq_mul_inv_iff_mul_eq₀ hc_ne, mul_comm]
    exact hcast
  rw [hchoose]

/-- Exact probability of the overcrowding event `outerCountEvent N R m` under $\mathcal{G}_N$:
$$\mathbb{P}_{\mathcal{G}_N}(\#\{\lambda : |\lambda| > R\} = m) =
\sum_{\#S = m} \tilde{P}_S.$$ -/
theorem prob_outerCountEvent_eq_sum_subsetWeight {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    (m : ℕ) :
    ginibreProbOuterCount N R m =
      ∑ S : SubsetOfCard N m, subsetWeight N R S.1 := by
  classical
  have : IsProbabilityMeasure (ginibreMeasure N) := isProbabilityMeasure_ginibreMeasure hN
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
  have hEnull_gin : (ginibreMeasure N) E_null = 0 := by
    rw [ginibreMeasure_def, withDensity_apply _ hEnull_meas]
    exact setLIntegral_measure_zero _ _ hEnull_vol
  have h_ae : outerCountEvent N R m =ᵐ[ginibreMeasure N]
      ⋃ J : SubsetOfCard N m, exactOuterSlotEvent N R J.1 := by
    refine measure_mono_null (fun lam hlam ↦ ?_) hEnull_gin
    by_contra hnot_null
    simp only [E_null, mem_iUnion, mem_ofPred_eq, not_exists] at hnot_null
    apply hlam
    simp only [outerCountEvent_def, mem_ofPred_eq, mem_iUnion, exactOuterSlotEvent]
    constructor
    · intro hcard
      let J₀ : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ R < ‖lam i‖)
      refine ⟨⟨J₀, hcard⟩, fun i hi ↦ (Finset.mem_filter.mp hi).2, fun i hi ↦ ?_⟩
      have hnot_gt : ¬(R < ‖lam i‖) := fun hgt ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      exact lt_of_le_of_ne (not_lt.mp hnot_gt) (hnot_null i)
    · rintro ⟨J, hgt, hlt⟩
      have hfilt : Finset.univ.filter (fun i : Fin N ↦ R < ‖lam i‖) = J.1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ ?_, fun hi ↦ hgt i hi⟩
        by_contra hiJ
        linarith [hlt i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiJ⟩)]
      rw [hfilt, J.2]
  have h_disj : Pairwise fun J₁ J₂ : SubsetOfCard N m ↦
      Disjoint (exactOuterSlotEvent N R J₁.1) (exactOuterSlotEvent N R J₂.1) := by
    intro J₁ J₂ hne
    rw [Set.disjoint_left]
    intro lam h1 h2
    apply hne
    ext i
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · by_contra hi2
      linarith [h1.1 i hi, h2.2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi2⟩)]
    · by_contra hi1
      linarith [h2.1 i hi, h1.2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi1⟩)]
  have h_real_ae : (ginibreMeasure N).real (outerCountEvent N R m) =
      (ginibreMeasure N).real (⋃ J : SubsetOfCard N m, exactOuterSlotEvent N R J.1) := by
    simp only [Measure.real, measure_congr h_ae]
  have hcard_sub : Fintype.card (SubsetOfCard N m) = Nat.choose N m := by
    rw [← Finset.card_univ]
    have hbij : (Finset.univ : Finset (SubsetOfCard N m)).card =
        (Finset.univ.powersetCard m).card :=
      Finset.card_bij (fun S _ ↦ S.1)
        (fun S _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun J hJ ↦ ⟨⟨J, (Finset.mem_powersetCard.mp hJ).2⟩, Finset.mem_univ _, rfl⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc ginibreProbOuterCount N R m
      = (ginibreMeasure N).real (⋃ J : SubsetOfCard N m, exactOuterSlotEvent N R J.1) := by
          rw [ginibreProbOuterCount_def, h_real_ae]
    _ = ∑ J : SubsetOfCard N m, (ginibreMeasure N).real (exactOuterSlotEvent N R J.1) :=
          measureReal_iUnion_fintype h_disj (fun J ↦ measurableSet_exactOuterSlotEvent N R J.1)
            (fun J ↦ (measure_lt_top (ginibreMeasure N) _).ne)
    _ = ∑ _ : SubsetOfCard N m,
          ((Nat.choose N m : ℝ)⁻¹ * ∑ S : SubsetOfCard N m, subsetWeight N R S.1) := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [ginibreMeasure_exactOuterSlotEvent hN hR J.1, J.2]
    _ = (Fintype.card (SubsetOfCard N m) : ℝ) *
          ((Nat.choose N m : ℝ)⁻¹ * ∑ S : SubsetOfCard N m, subsetWeight N R S.1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Nat.choose N m : ℝ) *
          ((Nat.choose N m : ℝ)⁻¹ * ∑ S : SubsetOfCard N m, subsetWeight N R S.1) := by
          rw [hcard_sub]
    _ = ∑ S : SubsetOfCard N m, subsetWeight N R S.1 := by
          by_cases hm : m ≤ N
          · have hc_ne : (Nat.choose N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
            rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
          · have h_empty : IsEmpty (SubsetOfCard N m) :=
              ⟨fun S ↦ hm (S.2 ▸ (Finset.card_le_univ S.1).trans_eq (Fintype.card_fin N))⟩
            simp

/-- For `1 ≤ N`, `m ≤ N`, and `0 < R`, the overcrowding probability `ginibreProbOuterCount N R m`
is strictly positive. -/
theorem ginibreProbOuterCount_pos {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) {R : ℝ} (hR : 0 < R) :
    0 < ginibreProbOuterCount N R m := by
  rw [prob_outerCountEvent_eq_sum_subsetWeight hN hR m]
  exact sum_subsetWeight_card_pos hm hN hR

/-- Equation (3.3) ($c = 1$ hole specialization): when all $N$ eigenvalues lie outside $D(0, R)$
($m = N$), the probability equals $\prod_{k=0}^{N-1} Q(k + 1, N R^2)$. -/
theorem prob_all_outer_eq_prod_regularizedUpperGamma {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    ginibreProbOuterCount N R N =
      ∏ k ∈ Finset.range N, Real.regularizedUpperGamma (k + 1) (N * R ^ 2) := by
  rw [prob_outerCountEvent_eq_sum_subsetWeight hN hR N]
  have huniv : ∀ S : SubsetOfCard N N, S.1 = Finset.univ := fun S ↦
    Finset.eq_univ_of_card S.1 (by simpa using S.2)
  have hcard : Fintype.card (SubsetOfCard N N) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨Finset.univ, by simp⟩, fun S ↦ Subtype.ext (huniv S)⟩
  simp_rw [huniv]
  rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul, subsetWeight_def,
    Finset.sdiff_self, Finset.prod_empty, mul_one, ← Fin.prod_univ_eq_prod_range]

/-! ### 2. Support-Restricted Conditioned Expectation Congruences -/

/-- Conditioned `k`-tuple expectation given `outerCountEvent N R m` without radial boundary
indicators. -/
noncomputable def condGinibreSumExp (N m k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) : ℂ :=
  Complex.ofReal (ginibreProbOuterCount N R m)⁻¹ *
    ∫ lam in outerCountEvent N R m,
      (∑ ι : Fin k ↪ Fin N, f (lam ∘ ι)) ∂(ginibreMeasure N)

/-- Unfolding lemma for `condGinibreSumExp`. -/
theorem condGinibreSumExp_def (N m k : ℕ) (R : ℝ) (f : (Fin k → ℂ) → ℂ) :
    condGinibreSumExp N m k R f =
      Complex.ofReal (ginibreProbOuterCount N R m)⁻¹ *
        ∫ lam in outerCountEvent N R m,
          (∑ ι : Fin k ↪ Fin N, f (lam ∘ ι)) ∂(ginibreMeasure N) := by
  dsimp only [condGinibreSumExp]

/-- If `f` vanishes whenever some coordinate has norm `≤ R`, `condGinibreSumExp` coincides with
`condGinibreOuterSumExp`. -/
theorem condGinibreSumExp_eq_outer {N m k : ℕ} (R : ℝ) {f : (Fin k → ℂ) → ℂ}
    (hf : ∀ x : Fin k → ℂ, (∃ a : Fin k, ‖x a‖ ≤ R) → f x = 0) :
    condGinibreSumExp N m k R f = condGinibreOuterSumExp N m k R f := by
  rw [condGinibreSumExp_def, condGinibreOuterSumExp_def]
  congr 1
  refine setIntegral_congr_fun (measurableSet_outerCountEvent N R m) fun lam _ ↦ ?_
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  by_cases h : ∀ a : Fin k, R < ‖lam (ι a)‖
  · have hp : (∏ a : Fin k, if R < ‖lam (ι a)‖ then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun a _ ↦ by simp [h a]
    rw [hp, one_mul]
  · push Not at h
    obtain ⟨a₀, ha₀⟩ := h
    have hp : (∏ a : Fin k, if R < ‖lam (ι a)‖ then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [not_lt.mpr ha₀])
    rw [hp, zero_mul, hf (lam ∘ ι) ⟨a₀, ha₀⟩]

/-- If `f` vanishes whenever some coordinate has norm `≥ R`, `condGinibreSumExp` coincides with
`condGinibreInnerSumExp`. -/
theorem condGinibreSumExp_eq_inner {N m k : ℕ} (R : ℝ) {f : (Fin k → ℂ) → ℂ}
    (hf : ∀ x : Fin k → ℂ, (∃ a : Fin k, R ≤ ‖x a‖) → f x = 0) :
    condGinibreSumExp N m k R f = condGinibreInnerSumExp N m k R f := by
  rw [condGinibreSumExp_def, condGinibreInnerSumExp_def]
  congr 1
  refine setIntegral_congr_fun (measurableSet_outerCountEvent N R m) fun lam _ ↦ ?_
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  by_cases h : ∀ a : Fin k, ‖lam (ι a)‖ < R
  · have hp : (∏ a : Fin k, if ‖lam (ι a)‖ < R then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun a _ ↦ by simp [h a]
    rw [hp, one_mul]
  · push Not at h
    obtain ⟨a₀, ha₀⟩ := h
    have hp : (∏ a : Fin k, if ‖lam (ι a)‖ < R then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [not_lt.mpr ha₀])
    rw [hp, zero_mul, hf (lam ∘ ι) ⟨a₀, ha₀⟩]

end

end Papers.arxiv_2511_12654
