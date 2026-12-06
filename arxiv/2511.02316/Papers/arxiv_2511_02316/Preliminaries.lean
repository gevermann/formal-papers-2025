module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangshuo Zhou, Zechun Hu, Renming Song,
   "Favorite sites of one-dimensional asymmetric simple random walk", arXiv:2511.02316v1,
   https://arxiv.org/abs/2511.02316. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.Ballot
public import Papers.arxiv_2511_02316.StoppingTimes

/-!
# Section 2 Preliminaries: Escape Probabilities, Binomial Return Bounds, and Local Time Laws

Formalizes Section 2 of Guangshuo Zhou, Zechun Hu, and Renming Song, *Favorite sites of
one-dimensional asymmetric simple random walk* (`arXiv:2511.02316v1`): Lemma 2.1 (`lem:2.1`),
Equation (2.1) (`eq:2.1`), Lemma 2.2 (`lem:2.2`), Equation (2.2) (`eq:2.2`), Lemma 2.3 (`lem:2.3`),
and Proposition 2.5 (`pro:2.5`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti TauCeti.Probability Asymptotics
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_02316

/-! ### 1. Path-law symmetries, one-step Markov shift, and hitting probabilities -/

private lemma integerWalk_map_add (p : unitInterval) (z c : ℤ) :
    (integerWalk p z).map (fun y : ℤ ↦ y + c) = integerWalk p (z + c) := by
  rw [integerWalk_apply, integerWalk_apply, bernoulliMeasure_def, bernoulliMeasure_def,
    Measure.map_add _ _ Measurable.of_discrete, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' Measurable.of_discrete, Measure.map_dirac' Measurable.of_discrete]
  · rw [show z + 1 + c = z + c + 1 by omega, show z - 1 + c = z + c - 1 by omega]
  · exact Measurable.of_discrete.aemeasurable
  · exact Measurable.of_discrete.aemeasurable

theorem walkLaw_map_add (p : unitInterval) (x c : ℤ) :
    (walkLaw p x).map (fun w n ↦ w n + c) = walkLaw p (x + c) := by
  rw [walkLaw_def, walkLaw_def, Measure.markovChainLaw_map_comp (Measure.dirac x) (integerWalk p)
    (integerWalk p) Measurable.of_discrete (fun z ↦ integerWalk_map_add p z c),
    Measure.map_dirac' Measurable.of_discrete]

private lemma integerWalk_map_neg (p : unitInterval) (z : ℤ) :
    (integerWalk p z).map (fun y : ℤ ↦ -y) = integerWalk (unitInterval.symm p) (-z) := by
  rw [integerWalk_apply, integerWalk_apply, bernoulliMeasure_def, bernoulliMeasure_def,
    Measure.map_add _ _ Measurable.of_discrete, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' Measurable.of_discrete, Measure.map_dirac' Measurable.of_discrete,
    unitInterval.symm_symm, add_comm]
  · rw [show -(z + 1) = -z - 1 by omega, show -(z - 1) = -z + 1 by omega]
  · exact Measurable.of_discrete.aemeasurable
  · exact Measurable.of_discrete.aemeasurable

theorem walkLaw_map_neg (p : unitInterval) (x : ℤ) :
    (walkLaw p x).map (fun w n ↦ -w n) = walkLaw (unitInterval.symm p) (-x) := by
  rw [walkLaw_def, walkLaw_def, Measure.markovChainLaw_map_comp (Measure.dirac x) (integerWalk p)
    (integerWalk (unitInterval.symm p)) Measurable.of_discrete (integerWalk_map_neg p),
    Measure.map_dirac' Measurable.of_discrete]

theorem walkLaw_real_preimage_shift (p : unitInterval) (x : ℤ) {E : Set (ℕ → ℤ)}
    (hE : MeasurableSet E) : (walkLaw p x).real (shift ℤ ⁻¹' E) =
      (p : ℝ) * (walkLaw p (x + 1)).real E + qParam p * (walkLaw p (x - 1)).real E := by
  have hshift := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) (integerWalk p) 1
  simp only [Function.iterate_one, pow_one, Measure.dirac_bind (Kernel.measurable _)] at hshift
  have hmap : (walkLaw p x).real (shift ℤ ⁻¹' E) = ((walkLaw p x).map (shift ℤ)).real E := by
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_shift hE]
  rw [hmap, walkLaw_def, hshift, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply_real (Kernel.aemeasurable _) hE (ae_of_all _ fun y ↦ measure_ne_top _ _),
    integerWalk_apply, integral_bernoulliMeasure]
  simp only [Kernel.markovChainKernel_apply, ← walkLaw_def, smul_eq_mul, qParam_apply]

private lemma ae_unit_steps_walkLaw (p : unitInterval) (x : ℤ) :
    ∀ᵐ ω ∂walkLaw p x, ω 0 = x ∧ ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1 := by
  rw [walkLaw_def]
  refine Filter.Eventually.and (markovChainLaw_dirac_ae_apply_zero (integerWalk p) x) ?_
  rw [ae_all_iff]; intro n
  let s : Set (ℤ × ℤ) := {q | q.2 = q.1 + 1 ∨ q.2 = q.1 - 1}
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  change ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (integerWalk p), (ω n, ω (n + 1)) ∈ s
  rw [ae_iff]; change markovChainLaw (Measure.dirac x) (integerWalk p)
    ((fun ω : ℕ → ℤ ↦ (ω n, ω (n + 1))) ⁻¹' sᶜ) = 0
  rw [← Measure.map_apply (by fun_prop) hs.compl, markovChainLaw_map_pair_succ,
    Measure.compProd_apply hs.compl]
  have hzero : ∀ z : ℤ, (integerWalk p) z (Prod.mk z ⁻¹' s)ᶜ = 0 := fun z ↦ by
    rw [integerWalk_apply]
    apply bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete <;> simp [s]
  simp_rw [Set.preimage_compl, hzero, lintegral_zero]

/-- Under rightward drift `1 / 2 < (p : ℝ) < 1`, the walk started at `x ≤ a` hits `a` a.s. -/
theorem walkLaw_hittingAfter_singleton_ne_top_real_of_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {x a : ℤ} (hxa : x ≤ a) :
    (walkLaw p x).real {w | hittingAfter (fun k w ↦ w k) {a} 0 w ≠ ⊤} = 1 := by
  have hneg_meas : Measurable (fun (w : ℕ → ℤ) (n : ℕ) ↦ -w n) :=
    measurable_pi_iff.mpr fun n ↦ Measurable.of_discrete.comp (measurable_pi_apply n)
  have hE : MeasurableSet {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {-a} 0 w ≠ ⊤} :=
    measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0
  have hpre : (fun (w : ℕ → ℤ) (n : ℕ) ↦ -w n) ⁻¹'
      {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {-a} 0 w ≠ ⊤} =
      {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {a} 0 w ≠ ⊤} := by
    ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff,
      Set.mem_singleton_iff, neg_eq_iff_eq_neg, neg_neg]
  have hmap : (walkLaw p x).real {w | hittingAfter (fun k w ↦ w k) {a} 0 w ≠ ⊤} =
      (walkLaw (unitInterval.symm p) (-x)).real
        {w | hittingAfter (fun k w ↦ w k) {-a} 0 w ≠ ⊤} := by
    rw [← walkLaw_map_neg p x, measureReal_def, measureReal_def, Measure.map_apply hneg_meas hE,
      hpre]
  rw [hmap, walkLaw_def, integerWalk_hittingAfter_singleton_ne_top_real
    (by rw [unitInterval.coe_symm_eq]; linarith) (by rw [unitInterval.coe_symm_eq]; linarith)
    (by omega : -a ≤ -x), unitInterval.coe_symm_eq, sub_sub_cancel]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -x - -a)
  rw [hk, zpow_natCast]
  exact min_eq_left (one_le_pow₀ ((one_le_div (by linarith)).mpr (by linarith)))

theorem walkLaw_hittingAfter_singleton_eq_top_real_of_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {x a : ℤ} (hxa : x ≤ a) :
    (walkLaw p x).real {w | hittingAfter (fun k w ↦ w k) {a} 0 w = ⊤} = 0 := by
  have hF : MeasurableSet {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {a} 0 w ≠ ⊤} :=
    measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0
  rw [show {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {a} 0 w = ⊤} =
      {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {a} 0 w ≠ ⊤}ᶜ by ext w; simp,
    probReal_compl_eq_one_sub hF,
    walkLaw_hittingAfter_singleton_ne_top_real_of_le hp hp1 hxa, sub_self]

/-! ### 2. Lemma 2.2 and Equation (2.2): Binomial Transition Probabilities and Return Tail -/

/-- **Lemma 2.2** (`lem:2.2`, `Hu-Song-Zhou-11-4.tex:161-166`, natural-exponent form). -/
theorem prob_walk_eq_of_even (p : unitInterval) (n : ℕ) (z : ℤ)
    (heven : Even ((n : ℤ) + z)) (hge : -(n : ℤ) ≤ z) :
    (walkLaw0 p).real {s : ℕ → ℤ | s n = z} =
      (n.choose (((n : ℤ) + z).toNat / 2) : ℝ) * (p : ℝ) ^ (((n : ℤ) + z).toNat / 2) *
        (qParam p) ^ (n - (((n : ℤ) + z).toNat / 2)) := by
  set k : ℕ := ((n : ℤ) + z).toNat / 2; obtain ⟨m, hm⟩ := heven
  have hk_eq : 2 * (k : ℤ) = (n : ℤ) + z := by dsimp [k]; omega
  have hz_eq : z = 0 + 2 * (k : ℤ) - (n : ℤ) := by omega
  have hp0 : 0 ≤ (p : ℝ) := p.2.1; have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  rw [measureReal_def, walkLaw0_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (Kernel.measurable _), hz_eq, integerWalk_pow_apply_singleton p n k 0,
    qParam_apply, ENNReal.toReal_ofReal (by positivity)]

/-- **Lemma 2.2** (`lem:2.2`, `Hu-Song-Zhou-11-4.tex:161-166`, `Real.rpow` form). -/
theorem prob_walk_eq_rpow_of_even (p : unitInterval) (n : ℕ) (z : ℤ)
    (heven : Even ((n : ℤ) + z)) (hge : -(n : ℤ) ≤ z) (hle : z ≤ (n : ℤ)) :
    (walkLaw0 p).real {s : ℕ → ℤ | s n = z} =
      (n.choose (((n : ℤ) + z).toNat / 2) : ℝ) * (p : ℝ) ^ (((n : ℝ) + (z : ℝ)) / 2) *
        (qParam p) ^ (((n : ℝ) - (z : ℝ)) / 2) := by
  rw [prob_walk_eq_of_even p n z heven hge]
  set k : ℕ := ((n : ℤ) + z).toNat / 2; obtain ⟨m, hm⟩ := heven
  have hk_int : 2 * (k : ℤ) = (n : ℤ) + z := by dsimp [k]; omega
  have hkn : k ≤ n := by omega
  have hk_real : (k : ℝ) = ((n : ℝ) + (z : ℝ)) / 2 := by
    have h1 : 2 * (k : ℝ) = (n : ℝ) + (z : ℝ) := by exact_mod_cast hk_int
    linarith
  have hnk_real : ((n - k : ℕ) : ℝ) = ((n : ℝ) - (z : ℝ)) / 2 := by
    rw [Nat.cast_sub hkn, hk_real]; ring
  rw [← hk_real, ← hnk_real, Real.rpow_natCast, Real.rpow_natCast]

theorem prob_walk_return_zero_even (p : unitInterval) (k : ℕ) :
    (walkLaw0 p).real {s : ℕ → ℤ | s (2 * k) = 0} =
      (k.centralBinom : ℝ) * ((p : ℝ) * qParam p) ^ k := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1; have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  rw [measureReal_def, walkLaw0_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (Kernel.measurable _), integerWalk_pow_even_apply_self p k 0,
    ENNReal.toReal_ofReal (by positivity), Nat.centralBinom_eq_two_mul_choose, qParam_apply,
    mul_pow, mul_assoc]

theorem prob_walk_return_zero_odd (p : unitInterval) (k : ℕ) :
    (walkLaw0 p).real {s : ℕ → ℤ | s (2 * k + 1) = 0} = 0 := by
  rw [measureReal_def, walkLaw0_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (Kernel.measurable _), integerWalk_pow_odd_apply_self p k 0,
    ENNReal.toReal_zero]

private lemma centralBinom_le_four_pow (k : ℕ) : (k.centralBinom : ℝ) ≤ 4 ^ k := by
  have hsq := TauCeti.centralBinom_div_four_pow_sq_le k
  have hle1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  exact (div_le_one (by positivity)).mp
    (abs_le_of_sq_le_sq' (hsq.trans (by simpa using hle1)) zero_le_one).2

theorem prob_walk_return_zero_le_sqrt_pow (p : unitInterval) (n : ℕ) :
    (walkLaw0 p).real {s : ℕ → ℤ | s n = 0} ≤ (Real.sqrt (4 * (p : ℝ) * qParam p)) ^ n := by
  have h1 : 0 ≤ (p : ℝ) := p.2.1
  have h2 : 0 ≤ qParam p := by rw [qParam_apply]; exact sub_nonneg.mpr p.2.2
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [prob_walk_return_zero_even, pow_mul, Real.sq_sqrt (by positivity),
      show 4 * (p : ℝ) * qParam p = 4 * ((p : ℝ) * qParam p) by ring,
      mul_pow 4 ((p : ℝ) * qParam p) k]
    exact mul_le_mul_of_nonneg_right (centralBinom_le_four_pow k) (pow_nonneg (mul_nonneg h1 h2) k)
  · rw [prob_walk_return_zero_odd]; positivity

/-- **Equation (2.2)** (`eq:2.2`, `Hu-Song-Zhou-11-4.tex:168-172`). -/
theorem prob_return_after_half_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {m : ℕ} :
    (walkLaw0 p).real {s : ℕ → ℤ | ∃ n : ℕ, (m : ℝ) / 2 ≤ (n : ℝ) ∧ s n = 0} ≤
      (4 * (p : ℝ) * qParam p) ^ ((m : ℝ) / 4) /
        (1 - Real.sqrt (4 * (p : ℝ) * qParam p)) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have h4pq_pos : 0 < 4 * (p : ℝ) * qParam p := four_mul_p_mul_qParam_pos hp0 hp1
  have h4pq_lt : 4 * (p : ℝ) * qParam p < 1 := four_mul_p_mul_qParam_lt_one (ne_of_gt hp)
  set r : ℝ := Real.sqrt (4 * (p : ℝ) * qParam p); have hr_pos : 0 < r := Real.sqrt_pos.mpr h4pq_pos
  have hr_lt : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt h4pq_pos.le h4pq_lt
  set N : ℕ := ⌈(m : ℝ) / 2⌉₊
  have hsub : {s : ℕ → ℤ | ∃ n : ℕ, (m : ℝ) / 2 ≤ (n : ℝ) ∧ s n = 0} ⊆
      ⋃ k : ℕ, {s : ℕ → ℤ | s (N + k) = 0} := by
    rintro s ⟨n, hmn, hsn⟩; have hNn : N ≤ n := Nat.ceil_le.mpr hmn
    exact Set.mem_iUnion.mpr ⟨n - N, by simpa [Nat.add_sub_of_le hNn] using hsn⟩
  have hsum : Summable (fun k : ℕ ↦ r ^ (N + k)) := by
    simp_rw [pow_add]; exact (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (r ^ N)
  have hmeas_le : walkLaw0 p {s : ℕ → ℤ | ∃ n : ℕ, (m : ℝ) / 2 ≤ (n : ℝ) ∧ s n = 0} ≤
      ENNReal.ofReal (∑' k : ℕ, r ^ (N + k)) := by
    calc walkLaw0 p {s : ℕ → ℤ | ∃ n : ℕ, (m : ℝ) / 2 ≤ (n : ℝ) ∧ s n = 0}
        ≤ walkLaw0 p (⋃ k : ℕ, {s : ℕ → ℤ | s (N + k) = 0}) := measure_mono hsub
      _ ≤ ∑' k : ℕ, walkLaw0 p {s : ℕ → ℤ | s (N + k) = 0} := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (r ^ (N + k)) := tsum_le_tsum fun k ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (walkLaw0 p) _)]
          exact ENNReal.ofReal_le_ofReal (prob_walk_return_zero_le_sqrt_pow p (N + k))
      _ = ENNReal.ofReal (∑' k : ℕ, r ^ (N + k)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)] at h1
  have hreal_le : (walkLaw0 p).real {s : ℕ → ℤ | ∃ n : ℕ, (m : ℝ) / 2 ≤ (n : ℝ) ∧ s n = 0} ≤
      r ^ N / (1 - r) := by
    rw [measureReal_def]; refine h1.trans (le_of_eq ?_)
    simp_rw [pow_add]; rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt, div_eq_mul_inv]
  refine hreal_le.trans (div_le_div_of_nonneg_right ?_ (by linarith))
  have hr_rpow : r ^ N ≤ r ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt.le (Nat.le_ceil _)
  have hr_eq : r ^ ((m : ℝ) / 2) = (4 * (p : ℝ) * qParam p) ^ ((m : ℝ) / 4) := by
    dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h4pq_pos.le]; ring_nf
  rwa [hr_eq] at hr_rpow

/-! ### 3. Lemma 2.1 and Equation (2.1): Escape Probability and No-Return Rate $\gamma(n)$ -/

theorem measurableSet_noReturnBeforeEvent (n : ℕ) : MeasurableSet (noReturnBeforeEvent n) := by
  rw [show noReturnBeforeEvent n =
      ⋂ i ∈ Set.Ico 1 n, (fun s : ℕ → ℤ ↦ s i) ⁻¹' ({0} : Set ℤ)ᶜ by
    ext s; simp [noReturnBeforeEvent_def]]
  exact MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
    MeasurableSet.of_discrete.preimage (measurable_pi_apply i)

theorem measurableSet_noReturnEverEvent : MeasurableSet noReturnEverEvent := by
  rw [show noReturnEverEvent = ⋂ i ∈ Set.Ici 1, (fun s : ℕ → ℤ ↦ s i) ⁻¹' ({0} : Set ℤ)ᶜ by
    ext s; simp [noReturnEverEvent_def]]
  exact MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
    MeasurableSet.of_discrete.preimage (measurable_pi_apply i)

theorem noReturnEverEvent_eq_preimage_shift :
    noReturnEverEvent = shift ℤ ⁻¹' {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {0} 0 w = ⊤} := by
  ext s
  simp only [noReturnEverEvent_def, Set.mem_ofPred_eq, Set.mem_preimage, hittingAfter_eq_top_iff,
    zero_le, Set.mem_singleton_iff, shift_apply, forall_true_left]
  exact ⟨fun h k ↦ h (k + 1) (by omega),
    fun h i hi ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact h k⟩

/-- **Lemma 2.1** (first display, `Hu-Song-Zhou-11-4.tex:145-147`). -/
theorem prob_noReturnEver_eq_gammaParam {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (walkLaw0 p).real noReturnEverEvent = gammaParam p := by
  have hE : MeasurableSet {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {0} 0 w = ⊤} := by
    rw [show {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {0} 0 w = ⊤} =
      {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {0} 0 w ≠ ⊤}ᶜ by ext w; simp]
    exact (measurableSet_hittingAfter_coord_ne_top (s := ({0} : Set ℤ))
      MeasurableSet.of_discrete 0).compl
  rw [noReturnEverEvent_eq_preimage_shift, walkLaw0_apply, walkLaw_real_preimage_shift p 0 hE]
  simp only [zero_add, zero_sub]
  have h1 : (walkLaw p 1).real {w | hittingAfter (fun k w ↦ w k) {0} 0 w = ⊤} =
      1 - (1 - (p : ℝ)) / p := by
    rw [walkLaw_def, integerWalk_hittingAfter_singleton_eq_top_real hp hp1 (a := 0) (x := 1)
      (by omega)]; simp
  have h2 : (walkLaw p (-1)).real {w | hittingAfter (fun k w ↦ w k) {0} 0 w = ⊤} = 0 :=
    walkLaw_hittingAfter_singleton_eq_top_real_of_le hp hp1 (by omega)
  rw [h1, h2, mul_zero, add_zero, gammaParam_eq_two_mul_sub_one]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  field_simp [hp0]; ring

/-- **Lemma 2.1** (positive-half-line escape form, `Hu-Song-Zhou-11-4.tex:145-147`). -/
theorem prob_pos_after_zero_eq_gammaParam {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (walkLaw0 p).real {s : ℕ → ℤ | ∀ i : ℕ, 1 ≤ i → 0 < s i} = gammaParam p := by
  have hpre : {s : ℕ → ℤ | ∀ i : ℕ, 1 ≤ i → 0 < s i} =
      shift ℤ ⁻¹' {w : ℕ → ℤ | ∀ k : ℕ, 0 < w k} := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_preimage, shift_apply]
    exact ⟨fun h k ↦ h (k + 1) (by omega),
      fun h i hi ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact h k⟩
  have hE : MeasurableSet {w : ℕ → ℤ | ∀ k : ℕ, 0 < w k} := by
    rw [show {w : ℕ → ℤ | ∀ k : ℕ, 0 < w k} =
      ⋂ k : ℕ, (fun w : ℕ → ℤ ↦ w k) ⁻¹' Set.Ioi 0 by ext w; simp]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply k)
  have hE0 : MeasurableSet {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {0} 0 w = ⊤} := by
    rw [show {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {0} 0 w = ⊤} =
      {w : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {0} 0 w ≠ ⊤}ᶜ by ext w; simp]
    exact (measurableSet_hittingAfter_coord_ne_top (s := ({0} : Set ℤ))
      MeasurableSet.of_discrete 0).compl
  rw [← prob_noReturnEver_eq_gammaParam hp hp1, hpre, noReturnEverEvent_eq_preimage_shift,
    walkLaw0_apply, walkLaw_real_preimage_shift p 0 hE, walkLaw_real_preimage_shift p 0 hE0]
  simp only [zero_add, zero_sub]
  have h1 : (walkLaw p 1).real {w | ∀ k : ℕ, 0 < w k} =
      (walkLaw p 1).real {w | hittingAfter (fun k w ↦ w k) {0} 0 w = ⊤} := by
    rw [measureReal_def, measureReal_def]; refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [ae_unit_steps_walkLaw p 1] with w ⟨hw0, hstep⟩
    change (∀ k : ℕ, 0 < w k) ↔ (hittingAfter (fun k w ↦ w k) {0} 0 w = ⊤)
    rw [hittingAfter_eq_top_iff]; simp only [zero_le, Set.mem_singleton_iff, forall_true_left]
    refine ⟨fun h k ↦ (h k).ne', fun h k ↦ ?_⟩
    induction k with
    | zero => omega
    | succ k ih => have := h (k + 1); rcases hstep k with hk1 | hk2 <;> omega
  have h2 : (walkLaw p (-1)).real {w | ∀ k : ℕ, 0 < w k} = 0 := by
    rw [measureReal_def]
    have hzero : walkLaw p (-1) {w | ∀ k : ℕ, 0 < w k} = 0 := by
      refine measure_mono_null (t := {w : ℕ → ℤ | w 0 ≠ -1})
        (fun w hw hw0 ↦ by have := hw 0; omega) ?_
      rw [walkLaw_def]
      simpa only [ae_iff, ne_eq] using markovChainLaw_dirac_ae_apply_zero (integerWalk p) (-1)
    rw [hzero, ENNReal.toReal_zero]
  have h3 : (walkLaw p (-1)).real {w | hittingAfter (fun k w ↦ w k) {0} 0 w = ⊤} = 0 :=
    walkLaw_hittingAfter_singleton_eq_top_real_of_le hp hp1 (by omega)
  rw [h1, h2, h3]

/-- **Lemma 2.1** ($\gamma(1) = 1$, `Hu-Song-Zhou-11-4.tex:150`). -/
@[simp]
theorem gammaSeq_one (p : unitInterval) : gammaSeq p 1 = 1 := by
  have huniv : noReturnBeforeEvent 1 = Set.univ := by
    ext s; simp only [noReturnBeforeEvent_def, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro i hi1 hi2; omega
  rw [gammaSeq_def, huniv, probReal_univ]

/-- **Lemma 2.1** (monotonicity $\gamma(1) \ge \gamma(2) \ge \cdots$,
`Hu-Song-Zhou-11-4.tex:150-151`). -/
theorem gammaSeq_antitone (p : unitInterval) : Antitone (fun n : ℕ ↦ gammaSeq p (n + 1)) := by
  intro _ _ hmn
  dsimp only
  rw [gammaSeq_def, gammaSeq_def]
  refine measureReal_mono (fun _ hs ↦ ?_) (measure_ne_top _ _)
  rw [noReturnBeforeEvent_def, Set.mem_ofPred_eq] at hs ⊢
  exact fun i hi1 hin ↦ hs i hi1 (by omega)

theorem gammaSeq_antitone_on_Ici (p : unitInterval) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    gammaSeq p n ≤ gammaSeq p m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hm hmn)
  exact gammaSeq_antitone p (by omega)

/-- **Lemma 2.1** ($\gamma(n) \ge \gamma$ for all $n$, `Hu-Song-Zhou-11-4.tex:150-151`). -/
theorem gammaParam_le_gammaSeq {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (n : ℕ) :
    gammaParam p ≤ gammaSeq p n := by
  rw [← prob_noReturnEver_eq_gammaParam hp hp1, gammaSeq_def]
  refine measureReal_mono (fun s hs ↦ ?_) (measure_ne_top (walkLaw0 p) _)
  rw [noReturnEverEvent_def, Set.mem_ofPred_eq] at hs
  rw [noReturnBeforeEvent_def, Set.mem_ofPred_eq]
  exact fun i hi1 _ ↦ hs i hi1

/-- **Lemma 2.1** ($\lim_{n \to \infty} \gamma(n) = \gamma$). -/
theorem tendsto_gammaSeq {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Tendsto (gammaSeq p) atTop (𝓝 (gammaParam p)) := by
  have hInter : (⋂ n : ℕ, noReturnBeforeEvent n) = noReturnEverEvent := by
    ext s; simp only [Set.mem_iInter, noReturnBeforeEvent_def, noReturnEverEvent_def,
      Set.mem_ofPred_eq]
    exact ⟨fun h i hi ↦ h (i + 1) i hi (Nat.lt_succ_self i), fun h _ i hi _ ↦ h i hi⟩
  have hanti : Antitone noReturnBeforeEvent := by
    intro _ _ hmn _ hs
    rw [noReturnBeforeEvent_def, Set.mem_ofPred_eq] at hs ⊢
    exact fun i hi1 him ↦ hs i hi1 (lt_of_lt_of_le him hmn)
  rw [← prob_noReturnEver_eq_gammaParam hp hp1, ← hInter]
  have ht := tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_noReturnBeforeEvent n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top (walkLaw0 p) _⟩
  have hgamma : gammaSeq p = fun n ↦ (walkLaw0 p (noReturnBeforeEvent n)).toReal := by
    funext n; rw [gammaSeq_def, measureReal_def]
  rw [hgamma]
  exact (ENNReal.tendsto_toReal (measure_ne_top (walkLaw0 p) _)).comp ht

private lemma hittingAfter_one_eq_succ_iff (s : ℕ → ℤ) (k : ℕ) :
    hittingAfter (fun j w ↦ w j) {0} 1 s = ((k + 1 : ℕ) : WithTop ℕ) ↔
      hittingAfter (fun j w ↦ w j) {0} 0 (shift ℤ s) = (k : WithTop ℕ) := by
  have hchar (m n : ℕ) (w : ℕ → ℤ) (hmn : m ≤ n) :
      hittingAfter (fun j u ↦ u j) {0} m w = (n : WithTop ℕ) ↔
        w n = 0 ∧ ∀ i : ℕ, m ≤ i → i < n → w i ≠ 0 := by
    constructor
    · intro h
      have hmem : w n = 0 := by
        have hm := hittingAfter_mem_set_of_ne_top (u := fun j (u : ℕ → ℤ) ↦ u j)
          (s := {0}) (n := m) (ω := w) (by simp [h])
        rwa [h, Set.mem_singleton_iff] at hm
      refine ⟨hmem, fun i hmi hin hi0 ↦ ?_⟩
      have hle := hittingAfter_le_of_mem (u := fun j (u : ℕ → ℤ) ↦ u j)
        hmi (Set.mem_singleton_iff.mpr hi0)
      rw [h] at hle; exact not_le_of_gt hin (WithTop.coe_le_coe.mp hle)
    · rintro ⟨hwn, havoid⟩
      refine le_antisymm (hittingAfter_le_of_mem hmn (Set.mem_singleton_iff.mpr hwn)) ?_
      induction h : hittingAfter (fun j u ↦ u j) {0} m w using WithTop.recTopCoe with
      | top => exact le_top
      | coe i =>
        refine WithTop.coe_le_coe.mpr ?_; by_contra! hin
        have hmi : m ≤ i := by
          have := le_hittingAfter (u := fun j (u : ℕ → ℤ) ↦ u j) (s := {0}) (n := m) (ω := w)
          rw [h] at this; exact WithTop.coe_le_coe.mp this
        have hwi : w i = 0 := by
          have hm := hittingAfter_mem_set_of_ne_top (u := fun j (u : ℕ → ℤ) ↦ u j)
            (s := {0}) (n := m) (ω := w) (by simp [h])
          rwa [h, Set.mem_singleton_iff] at hm
        exact havoid i hmi hin hwi
  rw [hchar 1 (k + 1) s (by omega), hchar 0 k (shift ℤ s) (Nat.zero_le k)]; simp only [shift_apply]
  refine and_congr_right' ⟨fun h i _ hik ↦ h (i + 1) (by omega) (by omega), fun h i hi1 hik1 ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1; exact h j (Nat.zero_le j) (by omega)

private lemma prob_hittingAfter_zero_from_one (p : unitInterval) {k : ℕ} (hk : 0 < k) :
    (walkLaw p 1).real {w | hittingAfter (fun j w ↦ w j) {0} 0 w = (k : WithTop ℕ)} =
      (1 / (k : ℝ)) * (walkLaw p 1).real {w | w k = 0} := by
  have hneg_meas : Measurable (fun (w : ℕ → ℤ) (n : ℕ) ↦ -w n) :=
    measurable_pi_iff.mpr fun n ↦ Measurable.of_discrete.comp (measurable_pi_apply n)
  have hE1 : MeasurableSet {w : ℕ → ℤ |
      hittingAfter (fun j w ↦ w j) {0} 0 w = (k : WithTop ℕ)} :=
    (measurableSet_singleton (k : WithTop ℕ)).preimage
      ((Filtration.adapted_piLE.isStoppingTime_hittingAfter MeasurableSet.of_discrete).measurable')
  have hE2 : MeasurableSet {w : ℕ → ℤ | w k = 0} :=
    MeasurableSet.preimage (t := ({0} : Set ℤ)) MeasurableSet.of_discrete (measurable_pi_apply k)
  have hpre1 : (fun (w : ℕ → ℤ) (n : ℕ) ↦ -w n) ⁻¹'
      {w : ℕ → ℤ | hittingAfter (fun j w ↦ w j) {0} 0 w = (k : WithTop ℕ)} =
      {w : ℕ → ℤ | hittingAfter (fun j w ↦ w j) {0} 0 w = (k : WithTop ℕ)} := by
    ext w
    have hhit : hittingAfter (fun j (u : ℕ → ℤ) ↦ u j) {0} 0 (fun n ↦ -w n) =
        hittingAfter (fun j u ↦ u j) {0} 0 w := by
      apply WithTop.eq_of_forall_le_coe_iff; intro m
      simp only [hittingAfter_le_iff (i := m), Set.mem_singleton_iff, neg_eq_zero]
    simp [hhit]
  have hpre2 : (fun (w : ℕ → ℤ) (n : ℕ) ↦ -w n) ⁻¹' {w : ℕ → ℤ | w k = 0} =
      {w : ℕ → ℤ | w k = 0} := by ext w; simp
  rw [show (walkLaw p 1).real {w | hittingAfter (fun j w ↦ w j) {0} 0 w = (k : WithTop ℕ)} =
      (walkLaw (unitInterval.symm p) (-1)).real
        {w | hittingAfter (fun j w ↦ w j) {0} 0 w = (k : WithTop ℕ)} by
      rw [← walkLaw_map_neg p 1, measureReal_def, measureReal_def, Measure.map_apply hneg_meas hE1,
        hpre1],
    show (walkLaw p 1).real {w | w k = 0} =
      (walkLaw (unitInterval.symm p) (-1)).real {w | w k = 0} by
      rw [← walkLaw_map_neg p 1, measureReal_def, measureReal_def, Measure.map_apply hneg_meas hE2,
        hpre2], walkLaw_def]
  simpa using integerWalk_hittingAfter_eq_div_real (unitInterval.symm p) (-1) 1 hk

private lemma prob_first_return_zero_eq (p : unitInterval) {k : ℕ} (hk : 0 < k) :
    (walkLaw0 p).real {s | hittingAfter (fun j s ↦ s j) {0} 1 s = ((k + 1 : ℕ) : WithTop ℕ)} =
      (1 / (k : ℝ)) * (walkLaw0 p).real {s | s (k + 1) = 0} := by
  have hE1 : MeasurableSet {w : ℕ → ℤ |
      hittingAfter (fun j w ↦ w j) {0} 0 w = (k : WithTop ℕ)} :=
    (measurableSet_singleton (k : WithTop ℕ)).preimage
      ((Filtration.adapted_piLE.isStoppingTime_hittingAfter MeasurableSet.of_discrete).measurable')
  have hE2 : MeasurableSet {w : ℕ → ℤ | w k = 0} :=
    MeasurableSet.preimage (t := ({0} : Set ℤ)) MeasurableSet.of_discrete (measurable_pi_apply k)
  rw [show {s : ℕ → ℤ | hittingAfter (fun j s ↦ s j) {0} 1 s = ((k + 1 : ℕ) : WithTop ℕ)} =
      shift ℤ ⁻¹' {w : ℕ → ℤ | hittingAfter (fun j w ↦ w j) {0} 0 w = (k : WithTop ℕ)} from
      Set.ext fun s ↦ hittingAfter_one_eq_succ_iff s k,
    show {s : ℕ → ℤ | s (k + 1) = 0} = shift ℤ ⁻¹' {w : ℕ → ℤ | w k = 0} from rfl,
    walkLaw0_apply, walkLaw_real_preimage_shift p 0 hE1, walkLaw_real_preimage_shift p 0 hE2]
  simp only [zero_add, zero_sub]
  have hm1 : (walkLaw p (-1)).real {w | hittingAfter (fun j w ↦ w j) {0} 0 w = (k : WithTop ℕ)} =
      (1 / (k : ℝ)) * (walkLaw p (-1)).real {w | w k = 0} := by
    rw [walkLaw_def]; simpa using integerWalk_hittingAfter_eq_div_real p (-1) 1 hk
  rw [prob_hittingAfter_zero_from_one p hk, hm1]; ring

private lemma prob_first_return_zero_le (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) :
    (walkLaw0 p).real {s | hittingAfter (fun j s ↦ s j) {0} 1 s = (m : WithTop ℕ)} ≤
      4 / (m : ℝ) ^ (3 / 2 : ℝ) * (Real.sqrt (4 * (p : ℝ) * qParam p)) ^ m := by
  have h1 : 0 ≤ (p : ℝ) := p.2.1
  have h2 : 0 ≤ qParam p := by rw [qParam_apply]; exact sub_nonneg.mpr p.2.2
  have h4pq_nonneg : 0 ≤ 4 * (p : ℝ) * qParam p := by positivity
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hpre : {s : ℕ → ℤ | hittingAfter (fun j s ↦ s j) {0} 1 s = ((1 : ℕ) : WithTop ℕ)} =
        shift ℤ ⁻¹' {w : ℕ → ℤ | hittingAfter (fun j w ↦ w j) {0} 0 w = (0 : WithTop ℕ)} :=
      Set.ext fun s ↦ hittingAfter_one_eq_succ_iff s 0
    have h0 : ∀ x : ℤ, x ≠ 0 →
        (walkLaw p x).real {w | hittingAfter (fun j w ↦ w j) {0} 0 w = (0 : WithTop ℕ)} = 0 := by
      intro x hx; rw [measureReal_def]
      have hnull : walkLaw p x {w |
          hittingAfter (fun j w ↦ w j) {0} 0 w = (0 : WithTop ℕ)} = 0 := by
        refine measure_mono_null (t := {w : ℕ → ℤ | w 0 ≠ x}) (fun w hw hw0 ↦ hx ?_) ?_
        · rw [Set.mem_ofPred_eq] at hw
          have hmem := hittingAfter_mem_set_of_ne_top (u := fun j (u : ℕ → ℤ) ↦ u j)
            (s := {0}) (n := 0) (ω := w) (by simp [hw])
          rw [hw, Set.mem_singleton_iff] at hmem; exact hw0.symm.trans hmem
        · rw [walkLaw_def]
          simpa only [ae_iff, ne_eq] using markovChainLaw_dirac_ae_apply_zero (integerWalk p) x
      rw [hnull, ENNReal.toReal_zero]
    have hE0 : MeasurableSet {w : ℕ → ℤ |
        hittingAfter (fun j w ↦ w j) {0} 0 w = (0 : WithTop ℕ)} :=
      (measurableSet_singleton (0 : WithTop ℕ)).preimage
        ((Filtration.adapted_piLE.isStoppingTime_hittingAfter
          MeasurableSet.of_discrete).measurable')
    rw [hpre, walkLaw0_apply, walkLaw_real_preimage_shift p 0 hE0,
      h0 (0 + 1) (by omega), h0 (0 - 1) (by omega), mul_zero, mul_zero, add_zero]; positivity
  · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have hj1 : 1 ≤ j := by omega
      have h2j1 : 2 * j = (2 * j - 1) + 1 := by omega
      rw [h2j1, prob_first_return_zero_eq p (by omega : 0 < 2 * j - 1), ← h2j1,
        prob_walk_return_zero_even, pow_mul, Real.sq_sqrt h4pq_nonneg,
        show 4 * (p : ℝ) * qParam p = 4 * ((p : ℝ) * qParam p) by ring,
        mul_pow 4 ((p : ℝ) * qParam p) j, ← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (mul_nonneg h1 h2) j)
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      have h2j_pos : (0 : ℝ) < ((2 * j : ℕ) : ℝ) := by positivity
      have h2jm1_ge : (j : ℝ) ≤ ((2 * j - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j ≤ 2 * j - 1)
      rw [show 1 / ((2 * j - 1 : ℕ) : ℝ) * (j.centralBinom : ℝ) =
          (1 / ((2 * j - 1 : ℕ) : ℝ) * ((j.centralBinom : ℝ) / 4 ^ j)) * 4 ^ j by field_simp]
      have hA_sq : (1 / ((2 * j - 1 : ℕ) : ℝ) * ((j.centralBinom : ℝ) / 4 ^ j)) ^ 2 ≤
          (4 / ((2 * j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, div_pow 4 (((2 * j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_natCast (((2 * j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul h2j_pos.le, show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num,
          Real.rpow_natCast]
        have hsq1 : (1 / ((2 * j - 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (j : ℝ) ^ 2 := by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hj_pos.le h2jm1_ge 2)
        have hsq2 : ((j.centralBinom : ℝ) / 4 ^ j) ^ 2 ≤ 1 / (j : ℝ) :=
          (TauCeti.centralBinom_div_four_pow_sq_le j).trans
            (one_div_le_one_div_of_le hj_pos (by linarith))
        calc (1 / ((2 * j - 1 : ℕ) : ℝ)) ^ 2 * ((j.centralBinom : ℝ) / 4 ^ j) ^ 2
            ≤ (1 / (j : ℝ) ^ 2) * (1 / (j : ℝ)) :=
              mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
          _ = 1 / (j : ℝ) ^ 3 := by field_simp
          _ ≤ 2 / (j : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
          _ = 4 ^ 2 / ((2 * j : ℕ) : ℝ) ^ 3 := by push_cast; field_simp [hj_pos.ne']; ring
      exact mul_le_mul_of_nonneg_right (abs_le_of_sq_le_sq' hA_sq (by positivity)).2 (by positivity)
    · rw [prob_first_return_zero_eq p (by omega : 0 < 2 * j), prob_walk_return_zero_odd, mul_zero]
      positivity

/-- **Lemma 2.1, Equation (2.1)** (`eq:2.1`, `Hu-Song-Zhou-11-4.tex:154-156`, explicit bound). -/
theorem gammaSeq_sub_gammaParam_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) :
    |gammaSeq p n - gammaParam p| ≤
      (4 / (1 - Real.sqrt (4 * (p : ℝ) * qParam p))) *
        ((4 * (p : ℝ) * qParam p) ^ ((n : ℝ) / 2) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have h4pq_pos : 0 < 4 * (p : ℝ) * qParam p := four_mul_p_mul_qParam_pos hp0 hp1
  have h4pq_lt : 4 * (p : ℝ) * qParam p < 1 := four_mul_p_mul_qParam_lt_one (ne_of_gt hp)
  set r : ℝ := Real.sqrt (4 * (p : ℝ) * qParam p); have hr_pos : 0 < r := Real.sqrt_pos.mpr h4pq_pos
  have hr_lt : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt h4pq_pos.le h4pq_lt
  have hsub_ever : noReturnEverEvent ⊆ noReturnBeforeEvent n := by
    intro s hs
    rw [noReturnEverEvent_def, Set.mem_ofPred_eq] at hs
    rw [noReturnBeforeEvent_def, Set.mem_ofPred_eq]
    exact fun i hi1 _ ↦ hs i hi1
  rw [abs_of_nonneg (sub_nonneg.mpr (gammaParam_le_gammaSeq hp hp1 n)), gammaSeq_def,
    ← prob_noReturnEver_eq_gammaParam hp hp1,
    ← measureReal_sdiff hsub_ever measurableSet_noReturnEverEvent (measure_ne_top (walkLaw0 p) _)]
  have hsub : noReturnBeforeEvent n \ noReturnEverEvent ⊆
      ⋃ k : ℕ, {s : ℕ → ℤ |
        hittingAfter (fun j s ↦ s j) {0} 1 s = ((n + k : ℕ) : WithTop ℕ)} := by
    rintro s ⟨hbefore, hnot_ever⟩
    rw [noReturnBeforeEvent_def, Set.mem_ofPred_eq] at hbefore
    have hne_top : hittingAfter (fun j s ↦ s j) {0} 1 s ≠ ⊤ := by
      rw [ne_eq, hittingAfter_eq_top_iff]; simpa [noReturnEverEvent_def] using hnot_ever
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have hnm : n ≤ m := by
      by_contra! hmn
      have h1m : 1 ≤ m := by
        have := le_hittingAfter (u := fun j (u : ℕ → ℤ) ↦ u j) (s := {0}) (n := 1) (ω := s)
        rw [← hm] at this; exact WithTop.coe_le_coe.mp this
      have hsm0 : s m = 0 := by
        have hmem := hittingAfter_mem_set_of_ne_top (u := fun j (u : ℕ → ℤ) ↦ u j)
          (s := {0}) (n := 1) (ω := s) hne_top
        rwa [← hm, Set.mem_singleton_iff] at hmem
      exact hbefore m h1m hmn hsm0
    exact Set.mem_iUnion.mpr ⟨m - n, by simpa [Nat.add_sub_of_le hnm] using hm.symm⟩
  have hsum : Summable (fun k : ℕ ↦ 4 / (n : ℝ) ^ (3 / 2 : ℝ) * r ^ (n + k)) := by
    simp_rw [pow_add, ← mul_assoc]
    exact (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  have hmeas_le : walkLaw0 p (noReturnBeforeEvent n \ noReturnEverEvent) ≤
      ENNReal.ofReal (∑' k : ℕ, (4 / (n : ℝ) ^ (3 / 2 : ℝ) * r ^ (n + k))) := by
    calc walkLaw0 p (noReturnBeforeEvent n \ noReturnEverEvent)
        ≤ walkLaw0 p (⋃ k : ℕ, {s : ℕ → ℤ |
            hittingAfter (fun j s ↦ s j) {0} 1 s = ((n + k : ℕ) : WithTop ℕ)}) := measure_mono hsub
      _ ≤ ∑' k : ℕ, walkLaw0 p {s : ℕ → ℤ |
            hittingAfter (fun j s ↦ s j) {0} 1 s = ((n + k : ℕ) : WithTop ℕ)} := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 / (n : ℝ) ^ (3 / 2 : ℝ) * r ^ (n + k)) :=
          tsum_le_tsum fun k ↦ by
            rw [← ENNReal.ofReal_toReal (measure_ne_top (walkLaw0 p) _)]
            refine ENNReal.ofReal_le_ofReal
              ((prob_first_return_zero_le p (by omega : 1 ≤ n + k)).trans
                (mul_le_mul_of_nonneg_right ?_ (by positivity)))
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_add_right n k)
                (by positivity))
      _ = ENNReal.ofReal (∑' k : ℕ, (4 / (n : ℝ) ^ (3 / 2 : ℝ) * r ^ (n + k))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)] at h1
  rw [measureReal_def]; refine h1.trans (le_of_eq ?_)
  simp_rw [pow_add, ← mul_assoc]; rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
  have hr_n : r ^ n = (4 * (p : ℝ) * qParam p) ^ ((n : ℝ) / 2) := by
    dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h4pq_pos.le]; ring_nf
  rw [hr_n]; ring

/-- **Lemma 2.1, Equation (2.1)** (`eq:2.1`, `Hu-Song-Zhou-11-4.tex:154-156`, `=O[atTop]` form). -/
theorem gammaSeq_sub_gammaParam_isBigO {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (fun n : ℕ ↦ gammaSeq p n - gammaParam p) =O[atTop]
      (fun n : ℕ ↦ (4 * (p : ℝ) * qParam p) ^ ((n : ℝ) / 2) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have h4pq_pos : 0 < 4 * (p : ℝ) * qParam p := four_mul_p_mul_qParam_pos hp0 hp1
  refine IsBigO.of_bound (4 / (1 - Real.sqrt (4 * (p : ℝ) * qParam p))) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact gammaSeq_sub_gammaParam_le hp hp1 hn

/-! ### 4. Lemma 2.3: Geometric Distribution of Total Local Time $\xi(z, \infty)$ -/

theorem measurable_totalLocalTimeNat (z : ℤ) :
    Measurable (fun s : ℕ → ℤ ↦ totalLocalTimeNat s z) := by
  rw [show (fun s : ℕ → ℤ ↦ totalLocalTimeNat s z) =
      fun s : ℕ → ℤ ↦ {n : ℕ | s (n + 1) = z}.ncard from
    funext fun s ↦ totalLocalTimeNat_eq_ncard_succ s z]
  exact measurable_ncard.comp (measurable_set_iff.mpr fun n ↦
    ((measurableSet_singleton z).preimage (measurable_pi_apply (n + 1))).mem)

theorem walkLaw_hittingAfter_self_one_ne_top_real {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (z : ℤ) :
    (walkLaw p z).real {s | hittingAfter (fun n s ↦ s n) {z} 1 s ≠ ⊤} = 2 * qParam p := by
  have hadd : Measurable (fun (w : ℕ → ℤ) (n : ℕ) ↦ w n + z) := by fun_prop
  have hE : MeasurableSet {s : ℕ → ℤ | hittingAfter (fun n s ↦ s n) {z} 1 s ≠ ⊤} :=
    measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 1
  have hpre : (fun (w : ℕ → ℤ) (n : ℕ) ↦ w n + z) ⁻¹'
      {s : ℕ → ℤ | hittingAfter (fun n s ↦ s n) {z} 1 s ≠ ⊤} = noReturnEverEventᶜ := by
    ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff,
      Set.mem_singleton_iff, add_eq_right, Set.mem_compl_iff, noReturnEverEvent_def]
  have hlaw : walkLaw p z = (walkLaw0 p).map (fun w n ↦ w n + z) := by
    simpa only [walkLaw0_apply, zero_add] using (walkLaw_map_add p 0 z).symm
  rw [show (walkLaw p z).real {s | hittingAfter (fun n s ↦ s n) {z} 1 s ≠ ⊤} =
      (walkLaw0 p).real noReturnEverEventᶜ by
      rw [hlaw, measureReal_def, measureReal_def, Measure.map_apply hadd hE, hpre],
    probReal_compl_eq_one_sub measurableSet_noReturnEverEvent,
    prob_noReturnEver_eq_gammaParam hp hp1, gammaParam_apply, qParam_apply]; ring

theorem walkLaw_hittingAfter_self_one_ne_top {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (z : ℤ) :
    walkLaw p z {s | hittingAfter (fun n s ↦ s n) {z} 1 s ≠ ⊤} =
      ENNReal.ofReal (2 * qParam p) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (walkLaw p z) _), ← measureReal_def,
    walkLaw_hittingAfter_self_one_ne_top_real hp hp1 z]

theorem walkLaw_real_totalLocalTimeNat_self_ge {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (z : ℤ) (k : ℕ) :
    (walkLaw p z).real {s | k ≤ totalLocalTimeNat s z} = (2 * qParam p) ^ k := by
  have hfin : ∀ᵐ s ∂walkLaw p z, {n : ℕ | s n = z}.Finite := by
    rw [walkLaw_def]
    filter_upwards [integerWalk_ae_forall_finite_setOf_eq p (ne_of_gt hp) (Measure.dirac z)]
      with s hs using hs z
  have h0 : ∀ᵐ s ∂walkLaw p z, s 0 = z := by
    rw [walkLaw_def]; exact markovChainLaw_dirac_ae_apply_zero (integerWalk p) z
  have heq : walkLaw p z {s | k ≤ totalLocalTimeNat s z} =
      walkLaw p z {s | successiveVisit (fun n s ↦ s n) z k s ≠ ⊤} := by
    refine measure_congr ?_; filter_upwards [hfin, h0] with s hs hs0
    rw [successiveVisit_ne_top_iff_lt_ncard (X := fun n (s : ℕ → ℤ) ↦ s n) hs,
      ncard_setOf_eq_eq_ncard_setOf_succ_add_one hs hs0, ← totalLocalTimeNat_eq_ncard_succ,
      Nat.lt_succ_iff]
  rw [measureReal_def, heq, walkLaw_def,
    Kernel.markovChainLaw_dirac_setOf_successiveVisit_ne_top, ← walkLaw_def,
    walkLaw_hittingAfter_self_one_ne_top hp hp1 z, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (two_mul_qParam_pos hp1).le]

theorem walkLaw_real_totalLocalTimeNat_ge_of_ne {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {x z : ℤ} (hxz : x ≠ z) {k : ℕ} (hk : 1 ≤ k) :
    (walkLaw p x).real {s | k ≤ totalLocalTimeNat s z} =
      (walkLaw p x).real {s | hittingAfter (fun n s ↦ s n) {z} 0 s ≠ ⊤} *
        (2 * qParam p) ^ (k - 1) := by
  have hfin : ∀ᵐ s ∂walkLaw p x, {n : ℕ | s n = z}.Finite := by
    rw [walkLaw_def]
    filter_upwards [integerWalk_ae_forall_finite_setOf_eq p (ne_of_gt hp) (Measure.dirac x)]
      with s hs using hs z
  have h0 : ∀ᵐ s ∂walkLaw p x, s 0 = x := by
    rw [walkLaw_def]; exact markovChainLaw_dirac_ae_apply_zero (integerWalk p) x
  have heq : walkLaw p x {s | k ≤ totalLocalTimeNat s z} =
      walkLaw p x {s | successiveVisit (fun n s ↦ s n) z (k - 1) s ≠ ⊤} := by
    refine measure_congr ?_; filter_upwards [hfin, h0] with s hs hs0
    have hncard : {n : ℕ | s n = z}.ncard = totalLocalTimeNat s z := by
      rw [totalLocalTimeNat_def]; congr 1; ext n; simp only [Set.mem_ofPred_eq, iff_and_self]
      intro hsn; by_contra! hn0
      exact hxz (hs0.symm.trans (Nat.le_zero.mp hn0 ▸ hsn))
    rw [successiveVisit_ne_top_iff_lt_ncard (X := fun n (s : ℕ → ℤ) ↦ s n) hs, hncard]
    omega
  rw [measureReal_def, heq, walkLaw_def, Measure.markovChainLaw_setOf_successiveVisit_ne_top,
    ← walkLaw_def, ← walkLaw_def, walkLaw_hittingAfter_self_one_ne_top hp hp1 z,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (two_mul_qParam_pos hp1).le,
    ← measureReal_def]

theorem prob_totalLocalTimeNat_ge_eq {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (z : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    (walkLaw0 p).real {s : ℕ → ℤ | k ≤ totalLocalTimeNat s z} =
      if z < 0 then (hParam p) ^ (-z) * (2 * qParam p) ^ (k - 1)
      else if z = 0 then (2 * qParam p) ^ k
      else (2 * qParam p) ^ (k - 1) := by
  split_ifs with hz_neg hz_zero
  · rw [walkLaw0_apply, walkLaw_real_totalLocalTimeNat_ge_of_ne hp hp1 (by omega) hk]; congr 1
    rw [walkLaw_def, integerWalk_hittingAfter_singleton_ne_top_real (by linarith) hp1
      (by omega : z ≤ 0), zero_sub, ← hParam_apply]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z)
    rw [hm, zpow_natCast]
    exact min_eq_right (pow_le_one₀ (hParam_pos (by linarith) hp1).le (hParam_lt_one hp).le)
  · subst hz_zero; exact walkLaw_real_totalLocalTimeNat_self_ge hp hp1 0 k
  · rw [walkLaw0_apply, walkLaw_real_totalLocalTimeNat_ge_of_ne hp hp1 (by omega) hk,
      walkLaw_hittingAfter_singleton_ne_top_real_of_le hp hp1 (by omega : 0 ≤ z), one_mul]

/-- Tail bound for total local time $\xi(z, \infty)$: for all $z \in \mathbb{Z}$ and $k \ge 1$,
$\mathbf{P}(\xi(z, \infty) \ge k) \le (2q)^{k-1}$. -/
theorem prob_totalLocalTimeNat_ge_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (z : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    (walkLaw0 p).real {s : ℕ → ℤ | k ≤ totalLocalTimeNat s z} ≤ (2 * qParam p) ^ (k - 1) := by
  have h2q_pos : 0 < 2 * qParam p := two_mul_qParam_pos hp1
  have h2q_lt : 2 * qParam p < 1 := two_mul_qParam_lt_one hp
  rw [prob_totalLocalTimeNat_ge_eq hp hp1 z hk]
  split_ifs with hz_neg hz_zero
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z); rw [hm, zpow_natCast]
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (hParam_pos (by linarith) hp1).le (hParam_lt_one hp).le)
  · rw [show k = (k - 1) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_right (by positivity) h2q_lt.le
  · exact le_rfl

/-- **Lemma 2.3** (`lem:2.3`, `Hu-Song-Zhou-11-4.tex:181-192`). -/
theorem prob_totalLocalTimeNat_eq {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (z : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    (walkLaw0 p).real {s : ℕ → ℤ | totalLocalTimeNat s z = k} =
      if z < 0 then (hParam p) ^ (-z) * (2 * qParam p) ^ (k - 1) * (1 - 2 * qParam p)
      else if z = 0 then (2 * qParam p) ^ k * (1 - 2 * qParam p)
      else (2 * qParam p) ^ (k - 1) * (1 - 2 * qParam p) := by
  have hdiff : {s : ℕ → ℤ | totalLocalTimeNat s z = k} =
      {s : ℕ → ℤ | k ≤ totalLocalTimeNat s z} \ {s : ℕ → ℤ | k + 1 ≤ totalLocalTimeNat s z} := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
  have hm : MeasurableSet {s : ℕ → ℤ | k + 1 ≤ totalLocalTimeNat s z} :=
    measurableSet_Ici.preimage (measurable_totalLocalTimeNat z)
  rw [hdiff, measureReal_sdiff (fun s hs ↦ by simp only [Set.mem_ofPred_eq] at hs ⊢; omega)
    hm (measure_ne_top (walkLaw0 p) _), prob_totalLocalTimeNat_ge_eq hp hp1 z hk,
    prob_totalLocalTimeNat_ge_eq hp hp1 z (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]
  split_ifs with hz_neg hz_zero
  · rw [show k = (k - 1) + 1 by omega, Nat.add_sub_cancel, pow_succ]; ring
  · rw [pow_succ]; ring
  · rw [show k = (k - 1) + 1 by omega, Nat.add_sub_cancel, pow_succ]; ring

/-! ### 5. Proposition 2.5: Two-Site Total Local Time Tail Bounds -/

private def twoSiteTau (z : ℤ) : (ℕ → ℤ) → WithTop ℕ :=
  hittingAfter (fun n s ↦ s n) ({0, z} : Set ℤ) 1
private def twoSiteShift (z : ℤ) : (ℕ → ℤ) → (ℕ → ℤ) :=
  stoppedValue (fun n ↦ (shift ℤ)^[n]) (twoSiteTau z)
private def twoSiteH (z y : ℤ) : Set (ℕ → ℤ) :=
  {s | stoppedValue (fun n s ↦ s n) (twoSiteTau z) s = y} ∩ {s | twoSiteTau z s ≠ ⊤}
private def twoSiteEvent (z : ℤ) (k : ℕ) : Set (ℕ → ℤ) :=
  {s : ℕ → ℤ | k ≤ totalLocalTimeNat s 0 + totalLocalTimeNat s z}
private lemma untopA_coe (t : ℕ) : (t : WithTop ℕ).untopA = t := rfl

private lemma isStoppingTime_twoSiteTau (z : ℤ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) (twoSiteTau z) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter MeasurableSet.of_discrete

private lemma measurable_twoSiteShift (z : ℤ) : Measurable (twoSiteShift z) :=
  measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
    (isStoppingTime_twoSiteTau z).measurable'

private lemma measurableSet_twoSiteH (z y : ℤ) : MeasurableSet (twoSiteH z y) := by
  have hτ := isStoppingTime_twoSiteTau z
  have hA : MeasurableSet[hτ.measurableSpace]
      {s : ℕ → ℤ | stoppedValue (fun n s ↦ s n) (twoSiteTau z) s = y} :=
    (measurableSet_singleton y).preimage (Filtration.adapted_piLE.measurable_stoppedValue hτ)
  exact (hτ.measurableSpace_le _ hA).inter
    ((measurableSet_singleton ⊤).preimage hτ.measurable').compl

private lemma measurableSet_twoSiteEvent (z : ℤ) (k : ℕ) : MeasurableSet (twoSiteEvent z k) :=
  measurableSet_Ici.preimage ((measurable_totalLocalTimeNat 0).add (measurable_totalLocalTimeNat z))

private lemma walkLaw_real_twoSiteH_inter_shift (p : unitInterval) (x z y : ℤ)
    {B : Set (ℕ → ℤ)} (hB : MeasurableSet B) :
    (walkLaw p x).real (twoSiteH z y ∩ twoSiteShift z ⁻¹' B) =
      (walkLaw p x).real (twoSiteH z y) * (walkLaw p y).real B := by
  have hτ := isStoppingTime_twoSiteTau z
  have hA : MeasurableSet[hτ.measurableSpace]
      {s : ℕ → ℤ | stoppedValue (fun n s ↦ s n) (twoSiteTau z) s = y} :=
    (measurableSet_singleton y).preimage (Filtration.adapted_piLE.measurable_stoppedValue hτ)
  have hsmul := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
    (Measure.dirac x) (integerWalk p) hτ hA (y := y) (fun _ hs ↦ hs.1)
  have heq : walkLaw p x (twoSiteH z y ∩ twoSiteShift z ⁻¹' B) =
      walkLaw p x (twoSiteH z y) * walkLaw p y B := by
    rw [Set.inter_comm, ← Measure.restrict_apply (hB.preimage (measurable_twoSiteShift z)),
      ← Measure.map_apply (measurable_twoSiteShift z) hB, walkLaw_def, walkLaw_def]
    simpa only [twoSiteH, twoSiteShift, smul_apply, smul_eq_mul] using
      congrArg (fun μ : Measure (ℕ → ℤ) ↦ μ B) hsmul
  rw [measureReal_def, heq, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma walkLaw_real_le_one (p : unitInterval) (x : ℤ) (E : Set (ℕ → ℤ)) :
    (walkLaw p x).real E ≤ 1 :=
  (measureReal_mono (Set.subset_univ E) (measure_ne_top _ _)).trans_eq probReal_univ

private lemma walkLaw_real_twoSiteTau_ne_top_inter_shift (p : unitInterval) (x : ℤ)
    {z : ℤ} (hz : 0 < z) {B : Set (ℕ → ℤ)} (hB : MeasurableSet B) :
    (walkLaw p x).real ({s | twoSiteTau z s ≠ ⊤} ∩ twoSiteShift z ⁻¹' B) =
      (walkLaw p x).real (twoSiteH z 0) * (walkLaw p 0).real B +
        (walkLaw p x).real (twoSiteH z z) * (walkLaw p z).real B := by
  have hunion : {s | twoSiteTau z s ≠ ⊤} ∩ twoSiteShift z ⁻¹' B =
      (twoSiteH z 0 ∩ twoSiteShift z ⁻¹' B) ∪ (twoSiteH z z ∩ twoSiteShift z ⁻¹' B) := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_union, twoSiteH, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hne, hB'⟩ ↦ ?_, fun h ↦ by rcases h with ⟨⟨_, hne⟩, hB'⟩ | ⟨⟨_, hne⟩, hB'⟩ <;>
      exact ⟨hne, hB'⟩⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    have ht' : hittingAfter (fun n (s : ℕ → ℤ) ↦ s n) ({0, z} : Set ℤ) 1 s = (t : WithTop ℕ) :=
      ht.symm
    have hmem := hittingAfter_mem_set_of_ne_top (u := fun n (s : ℕ → ℤ) ↦ s n)
      (s := ({0, z} : Set ℤ)) (n := 1) (ω := s) hne
    rw [ht'] at hmem
    have hstop : stoppedValue (fun n s ↦ s n) (twoSiteTau z) s = s t := by
      simp [stoppedValue, ← ht, untopA_coe]
    rcases hmem with h0 | hzs
    · exact Or.inl ⟨⟨hstop.trans h0, hne⟩, hB'⟩
    · exact Or.inr ⟨⟨hstop.trans (Set.mem_singleton_iff.mp hzs), hne⟩, hB'⟩
  have hdisj : Disjoint (twoSiteH z 0 ∩ twoSiteShift z ⁻¹' B)
      (twoSiteH z z ∩ twoSiteShift z ⁻¹' B) := by
    rw [Set.disjoint_iff]; rintro s ⟨⟨⟨h0, _⟩, _⟩, ⟨⟨hzs, _⟩, _⟩⟩
    have : (0 : ℤ) = z := h0.symm.trans hzs; omega
  have hmz : MeasurableSet (twoSiteH z z ∩ twoSiteShift z ⁻¹' B) :=
    (measurableSet_twoSiteH z z).inter (hB.preimage (measurable_twoSiteShift z))
  rw [hunion, measureReal_union hdisj hmz (measure_ne_top _ _) (measure_ne_top _ _),
    walkLaw_real_twoSiteH_inter_shift p x z 0 hB, walkLaw_real_twoSiteH_inter_shift p x z z hB]

private lemma twoSite_prob_H0_add_Hz_le_one (p : unitInterval) (x : ℤ) {z : ℤ} (hz : 0 < z) :
    (walkLaw p x).real (twoSiteH z 0) + (walkLaw p x).real (twoSiteH z z) ≤ 1 := by
  have h := walkLaw_real_twoSiteTau_ne_top_inter_shift p x hz MeasurableSet.univ
  simp only [Set.preimage_univ, Set.inter_univ, probReal_univ, mul_one] at h
  rw [← h]; exact walkLaw_real_le_one p x _

private lemma twoSite_hit_subset (z y : ℤ) :
    {s | twoSiteTau z s ≠ ⊤} ∩
      twoSiteShift z ⁻¹' {w | hittingAfter (fun n w ↦ w n) {y} 0 w ≠ ⊤} ⊆
      {s | hittingAfter (fun n s ↦ s n) {y} 1 s ≠ ⊤} := by
  rintro s ⟨hne, hhit⟩; obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  have ht' : hittingAfter (fun n (s : ℕ → ℤ) ↦ s n) ({0, z} : Set ℤ) 1 s = (t : WithTop ℕ) :=
    ht.symm
  have h1t : 1 ≤ t := by
    have := le_hittingAfter (u := fun n (s : ℕ → ℤ) ↦ s n) (s := ({0, z} : Set ℤ)) (n := 1) (ω := s)
    rw [ht'] at this; exact WithTop.coe_le_coe.mp this
  rw [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff] at hhit
  push Not at hhit; obtain ⟨m, _, hm⟩ := hhit
  have hm' : s (m + t) = y := by simpa [twoSiteShift, stoppedValue, ← ht, untopA_coe] using hm
  rw [Set.mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff]; push Not
  exact ⟨m + t, by omega, Set.mem_singleton_iff.mpr hm'⟩

private lemma twoSite_prob_H_weighted_bounds {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {z : ℤ} (hz : 0 < z) :
    (walkLaw p 0).real (twoSiteH z 0) ≤ 2 * qParam p ∧
    (walkLaw p 0).real (twoSiteH z 0) +
      (walkLaw p 0).real (twoSiteH z z) * (hParam p) ^ ((z : ℝ) / 2) ≤
      (2 * qParam p + (hParam p) ^ ((z : ℝ) / 2)) / (1 + (hParam p) ^ ((z : ℝ) / 2)) ∧
    (walkLaw p z).real (twoSiteH z 0) +
      (walkLaw p z).real (twoSiteH z z) * (hParam p) ^ ((z : ℝ) / 2) ≤
      ((2 * qParam p + (hParam p) ^ ((z : ℝ) / 2)) / (1 + (hParam p) ^ ((z : ℝ) / 2))) *
        (hParam p) ^ ((z : ℝ) / 2) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hh_pos : 0 < hParam p := hParam_pos hp0 hp1
  set r : ℝ := (hParam p) ^ ((z : ℝ) / 2); have hr_pos : 0 < r := Real.rpow_pos_of_pos hh_pos _
  have hr_sq : r ^ 2 = (hParam p) ^ z := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le,
      show (z : ℝ) / 2 * (2 : ℕ) = (z : ℝ) by push_cast; ring, Real.rpow_intCast]
  have hB0 : MeasurableSet {w : ℕ → ℤ | hittingAfter (fun n w ↦ w n) {0} 0 w ≠ ⊤} :=
    measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0
  have hBz : MeasurableSet {w : ℕ → ℤ | hittingAfter (fun n w ↦ w n) {z} 0 w ≠ ⊤} :=
    measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0
  have hP0_B0 : (walkLaw p 0).real {w | hittingAfter (fun n w ↦ w n) {0} 0 w ≠ ⊤} = 1 :=
    walkLaw_hittingAfter_singleton_ne_top_real_of_le hp hp1 le_rfl
  have hPz_B0 : (walkLaw p z).real {w | hittingAfter (fun n w ↦ w n) {0} 0 w ≠ ⊤} = r ^ 2 := by
    rw [hr_sq, walkLaw_def, integerWalk_hittingAfter_singleton_ne_top_real hp0 hp1 hz.le,
      sub_zero, ← hParam_apply]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hz.le
    rw [hm, zpow_natCast]; exact min_eq_right (pow_le_one₀ hh_pos.le (hParam_lt_one hp).le)
  have hP0_Bz : (walkLaw p 0).real {w | hittingAfter (fun n w ↦ w n) {z} 0 w ≠ ⊤} = 1 :=
    walkLaw_hittingAfter_singleton_ne_top_real_of_le hp hp1 hz.le
  have hPz_Bz : (walkLaw p z).real {w | hittingAfter (fun n w ↦ w n) {z} 0 w ≠ ⊤} = 1 :=
    walkLaw_hittingAfter_singleton_ne_top_real_of_le hp hp1 le_rfl
  have h1 : (walkLaw p 0).real (twoSiteH z 0) + (walkLaw p 0).real (twoSiteH z z) * r ^ 2 ≤
      2 * qParam p := by
    have hstep := walkLaw_real_twoSiteTau_ne_top_inter_shift p 0 hz hB0
    rw [hP0_B0, hPz_B0, mul_one] at hstep
    rw [← hstep, ← walkLaw_hittingAfter_self_one_ne_top_real hp hp1 0]
    exact measureReal_mono (twoSite_hit_subset z 0) (measure_ne_top _ _)
  have h2 : (walkLaw p 0).real (twoSiteH z 0) + (walkLaw p 0).real (twoSiteH z z) ≤ 1 :=
    twoSite_prob_H0_add_Hz_le_one p 0 hz
  have h3 : (walkLaw p z).real (twoSiteH z 0) + (walkLaw p z).real (twoSiteH z z) * r ^ 2 ≤
      r ^ 2 := by
    have hstep := walkLaw_real_twoSiteTau_ne_top_inter_shift p z hz hB0
    rw [hP0_B0, hPz_B0, mul_one] at hstep; rw [← hstep, ← hPz_B0]
    refine measureReal_mono ((twoSite_hit_subset z 0).trans fun s hs ↦ ?_) (measure_ne_top _ _)
    exact ne_of_lt (lt_of_le_of_lt (hittingAfter_mono _ _ (Nat.zero_le 1) s)
      (WithTop.lt_top_iff_ne_top.mpr hs))
  have h4 : (walkLaw p z).real (twoSiteH z 0) + (walkLaw p z).real (twoSiteH z z) ≤
      2 * qParam p := by
    have hstep := walkLaw_real_twoSiteTau_ne_top_inter_shift p z hz hBz
    rw [hP0_Bz, hPz_Bz, mul_one, mul_one] at hstep
    rw [← hstep, ← walkLaw_hittingAfter_self_one_ne_top_real hp hp1 z]
    exact measureReal_mono (twoSite_hit_subset z z) (measure_ne_top _ _)
  have hH0_le : (walkLaw p 0).real (twoSiteH z 0) ≤ 2 * qParam p := by
    have : 0 ≤ (walkLaw p 0).real (twoSiteH z z) * r ^ 2 := by positivity
    linarith
  have hlin (a b u v : ℝ) (hu : a + b * r ^ 2 ≤ u) (hv : a + b ≤ v) :
      a + b * r ≤ (u + v * r) / (1 + r) := by
    rw [le_div_iff₀ (by linarith)]
    rw [show (a + b * r) * (1 + r) = (a + b * r ^ 2) + (a + b) * r by ring]; nlinarith
  refine ⟨hH0_le, by simpa only [one_mul] using hlin _ _ _ _ h1 h2,
    (hlin _ _ _ _ h3 h4).trans (le_of_eq ?_)⟩
  field_simp [(by linarith : 1 + r ≠ 0)]; ring

private lemma twoSiteEvent_step_le (p : unitInterval) (x : ℤ) {z : ℤ}
    (hp : 1 / 2 < (p : ℝ)) (hz : 0 < z) (k : ℕ) :
    (walkLaw p x).real (twoSiteEvent z (k + 1)) ≤
      (walkLaw p x).real (twoSiteH z 0) * (walkLaw p 0).real (twoSiteEvent z k) +
        (walkLaw p x).real (twoSiteH z z) * (walkLaw p z).real (twoSiteEvent z k) := by
  rw [← walkLaw_real_twoSiteTau_ne_top_inter_shift p x hz (measurableSet_twoSiteEvent z k)]
  let F : Set (ℕ → ℤ) := {s | {n : ℕ | s n = 0}.Finite ∧ {n : ℕ | s n = z}.Finite}
  have hF_ae : ∀ᵐ s ∂walkLaw p x, s ∈ F := by
    rw [walkLaw_def]
    filter_upwards [integerWalk_ae_forall_finite_setOf_eq p (ne_of_gt hp) (Measure.dirac x)]
      with s hs using ⟨hs 0, hs z⟩
  have hF_eq : (walkLaw p x).real (twoSiteEvent z (k + 1)) =
      (walkLaw p x).real (F ∩ twoSiteEvent z (k + 1)) := by
    rw [measureReal_def, measureReal_def]; refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [hF_ae] with s hs using ⟨fun h ↦ ⟨hs, h⟩, fun h ↦ h.2⟩
  rw [hF_eq]; refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro s ⟨⟨hfin0, hfinz⟩, hk1⟩; rw [twoSiteEvent, Set.mem_ofPred_eq] at hk1
  have hne : twoSiteTau z s ≠ ⊤ := by
    intro htop; rw [twoSiteTau, hittingAfter_eq_top_iff] at htop
    have h0 : totalLocalTimeNat s 0 = 0 := by
      have hemp : {i : ℕ | 0 < i ∧ s i = 0} = ∅ := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hi hsi; exact htop i hi (Or.inl hsi)
      rw [totalLocalTimeNat_def, hemp, Set.ncard_empty]
    have hzs : totalLocalTimeNat s z = 0 := by
      have hemp : {i : ℕ | 0 < i ∧ s i = z} = ∅ := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hi hsi; exact htop i hi (Or.inr (Set.mem_singleton_iff.mpr hsi))
      rw [totalLocalTimeNat_def, hemp, Set.ncard_empty]
    omega
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  have ht' : hittingAfter (fun n (s : ℕ → ℤ) ↦ s n) ({0, z} : Set ℤ) 1 s = (t : WithTop ℕ) :=
    ht.symm
  have hbound_site (y : ℤ) (hy : y = 0 ∨ y = z) (hfin_y : {n : ℕ | s n = y}.Finite) :
      totalLocalTimeNat s y ≤
        totalLocalTimeNat (twoSiteShift z s) y + if s t = y then 1 else 0 := by
    let S_y : Set ℕ := {m : ℕ | 0 < m ∧ (twoSiteShift z s) m = y}
    have hinj : Function.Injective (fun m : ℕ ↦ m + t) := fun a b h ↦ Nat.add_right_cancel h
    have himg_sub : (fun m : ℕ ↦ m + t) '' S_y ⊆ {n : ℕ | s n = y} := by
      rintro _ ⟨m, ⟨_, hm⟩, rfl⟩; simpa [twoSiteShift, stoppedValue, ← ht, untopA_coe] using hm
    have himg_fin : ((fun m : ℕ ↦ m + t) '' S_y).Finite := hfin_y.subset himg_sub
    have hcard_img :
        ((fun m : ℕ ↦ m + t) '' S_y).ncard = totalLocalTimeNat (twoSiteShift z s) y := by
      rw [totalLocalTimeNat_def]
      exact Set.ncard_image_of_injective S_y hinj
    have hnot_before (i : ℕ) (hi1 : 1 ≤ i) (hit : i < t) : s i ≠ y := by
      intro hsiy
      have hmem : s i ∈ ({0, z} : Set ℤ) := by
        rcases hy with rfl | rfl <;>
          [exact Or.inl hsiy; exact Or.inr (Set.mem_singleton_iff.mpr hsiy)]
      have hle := hittingAfter_le_of_mem (u := fun n (s : ℕ → ℤ) ↦ s n)
        (s := ({0, z} : Set ℤ)) hi1 hmem
      rw [ht'] at hle; exact not_le_of_gt hit (WithTop.coe_le_coe.mp hle)
    split_ifs with hsty
    · have hsub : {i : ℕ | 0 < i ∧ s i = y} ⊆ insert t ((fun m : ℕ ↦ m + t) '' S_y) := by
        rintro i ⟨hi0, hsiy⟩
        have hti : t ≤ i := by by_contra! hit; exact hnot_before i hi0 hit hsiy
        rcases eq_or_lt_of_le hti with rfl | hlt
        · exact Set.mem_insert t _
        · refine Set.mem_insert_of_mem t ⟨i - t, ⟨by omega, ?_⟩, Nat.sub_add_cancel hti⟩
          simpa [twoSiteShift, stoppedValue, ← ht, untopA_coe, Nat.sub_add_cancel hti] using hsiy
      calc totalLocalTimeNat s y
          ≤ (insert t ((fun m : ℕ ↦ m + t) '' S_y)).ncard := by
            rw [totalLocalTimeNat_def]; exact Set.ncard_le_ncard hsub (himg_fin.insert t)
        _ ≤ ((fun m : ℕ ↦ m + t) '' S_y).ncard + 1 := Set.ncard_insert_le _ _
        _ = totalLocalTimeNat (twoSiteShift z s) y + 1 := by rw [hcard_img]
    · have hsub : {i : ℕ | 0 < i ∧ s i = y} ⊆ (fun m : ℕ ↦ m + t) '' S_y := by
        rintro i ⟨hi0, hsiy⟩
        have hti : t < i := by
          by_contra! hit
          rcases eq_or_lt_of_le hit with rfl | hlt
          · exact hsty hsiy
          · exact hnot_before i hi0 hlt hsiy
        refine ⟨i - t, ⟨by omega, ?_⟩, Nat.sub_add_cancel hti.le⟩
        simpa [twoSiteShift, stoppedValue, ← ht, untopA_coe, Nat.sub_add_cancel hti.le] using hsiy
      calc totalLocalTimeNat s y
          ≤ ((fun m : ℕ ↦ m + t) '' S_y).ncard := by
            rw [totalLocalTimeNat_def]; exact Set.ncard_le_ncard hsub himg_fin
        _ = totalLocalTimeNat (twoSiteShift z s) y + 0 := by rw [hcard_img, add_zero]
  have hb0 := hbound_site 0 (Or.inl rfl) hfin0; have hbz := hbound_site z (Or.inr rfl) hfinz
  have hite_le : (if s t = 0 then 1 else 0) + (if s t = z then 1 else 0) ≤ 1 := by
    by_cases h0 : s t = 0 <;> by_cases hzs : s t = z <;> simp_all
  refine ⟨hne, ?_⟩; rw [Set.mem_preimage, twoSiteEvent, Set.mem_ofPred_eq]; omega

private lemma twoSite_prob_from_z_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {z : ℤ} (hz : 0 < z) (k : ℕ) :
    (walkLaw p z).real (twoSiteEvent z k) ≤
      ((2 * qParam p + (hParam p) ^ ((z : ℝ) / 2)) / (1 + (hParam p) ^ ((z : ℝ) / 2))) ^ k := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hh_pos : 0 < hParam p := hParam_pos hp0 hp1
  set r : ℝ := (hParam p) ^ ((z : ℝ) / 2); set ρ : ℝ := (2 * qParam p + r) / (1 + r)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hh_pos _
  have hr_le_one : r ≤ 1 := Real.rpow_le_one hh_pos.le (hParam_lt_one hp).le (by positivity)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; have := two_mul_qParam_pos hp1; positivity
  obtain ⟨_, hstep0, hstepz⟩ := twoSite_prob_H_weighted_bounds hp hp1 hz
  have hpair : ∀ n : ℕ,
      (walkLaw p 0).real (twoSiteEvent z n) ≤ (1 / r) * ρ ^ n ∧
      (walkLaw p z).real (twoSiteEvent z n) ≤ ρ ^ n := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, mul_one]
      exact ⟨(walkLaw_real_le_one p 0 _).trans ((one_le_div hr_pos).mpr hr_le_one),
        walkLaw_real_le_one p z _⟩
    | succ n ih =>
      rcases ih with ⟨ih0, ihz⟩; constructor
      · calc (walkLaw p 0).real (twoSiteEvent z (n + 1))
            ≤ (walkLaw p 0).real (twoSiteH z 0) * ((1 / r) * ρ ^ n) +
                (walkLaw p 0).real (twoSiteH z z) * ρ ^ n :=
              (twoSiteEvent_step_le p 0 hp hz n).trans
                (add_le_add (mul_le_mul_of_nonneg_left ih0 measureReal_nonneg)
                  (mul_le_mul_of_nonneg_left ihz measureReal_nonneg))
          _ = ((1 / r) * ρ ^ n) *
                ((walkLaw p 0).real (twoSiteH z 0) + (walkLaw p 0).real (twoSiteH z z) * r) := by
              field_simp [hr_pos.ne']
          _ ≤ ((1 / r) * ρ ^ n) * ρ := mul_le_mul_of_nonneg_left hstep0 (by positivity)
          _ = (1 / r) * ρ ^ (n + 1) := by rw [pow_succ, mul_assoc]
      · calc (walkLaw p z).real (twoSiteEvent z (n + 1))
            ≤ (walkLaw p z).real (twoSiteH z 0) * ((1 / r) * ρ ^ n) +
                (walkLaw p z).real (twoSiteH z z) * ρ ^ n :=
              (twoSiteEvent_step_le p z hp hz n).trans
                (add_le_add (mul_le_mul_of_nonneg_left ih0 measureReal_nonneg)
                  (mul_le_mul_of_nonneg_left ihz measureReal_nonneg))
          _ = ((1 / r) * ρ ^ n) *
                ((walkLaw p z).real (twoSiteH z 0) + (walkLaw p z).real (twoSiteH z z) * r) := by
              field_simp [hr_pos.ne']
          _ ≤ ((1 / r) * ρ ^ n) * (ρ * r) := mul_le_mul_of_nonneg_left hstepz (by positivity)
          _ = ρ ^ (n + 1) := by rw [pow_succ]; field_simp [hr_pos.ne']
  exact (hpair k).2

private lemma twoSite_prob_from_zero_le_of_ge {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {z : ℤ} (hz : 0 < z)
    {ρ0 : ℝ} (hρ_ge : (2 * qParam p + (hParam p) ^ ((z : ℝ) / 2)) /
      (1 + (hParam p) ^ ((z : ℝ) / 2)) ≤ ρ0)
    (hρ_lt : ρ0 < 1) (k : ℕ) :
    (walkLaw0 p).real (twoSiteEvent z k) ≤ (1 / (ρ0 - 2 * qParam p)) * ρ0 ^ k := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hh_pos : 0 < hParam p := hParam_pos hp0 hp1
  set r : ℝ := (hParam p) ^ ((z : ℝ) / 2); set ρ : ℝ := (2 * qParam p + r) / (1 + r)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hh_pos _
  have h2q_lt : 2 * qParam p < 1 := two_mul_qParam_lt_one hp
  have h2q_lt_ρ : 2 * qParam p < ρ := by dsimp [ρ]; rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hdiff_pos : 0 < ρ0 - 2 * qParam p := by linarith
  have hdiff_le_one : ρ0 - 2 * qParam p ≤ 1 := by linarith [two_mul_qParam_pos hp1]
  have hρ_pos : 0 < ρ := by linarith [two_mul_qParam_pos hp1]
  obtain ⟨hH0_le, _, _⟩ := twoSite_prob_H_weighted_bounds hp hp1 hz
  have hHz_le : (walkLaw p 0).real (twoSiteH z z) ≤ 1 := walkLaw_real_le_one p 0 _
  induction k with
  | zero =>
    simp only [pow_zero, mul_one]
    exact (walkLaw_real_le_one p 0 _).trans ((one_le_div hdiff_pos).mpr hdiff_le_one)
  | succ k ih =>
    have hPz : (walkLaw p z).real (twoSiteEvent z k) ≤ ρ0 ^ k :=
      (twoSite_prob_from_z_le hp hp1 hz k).trans (pow_le_pow_left₀ hρ_pos.le hρ_ge k)
    calc (walkLaw0 p).real (twoSiteEvent z (k + 1))
        ≤ (walkLaw p 0).real (twoSiteH z 0) * (walkLaw0 p).real (twoSiteEvent z k) +
            (walkLaw p 0).real (twoSiteH z z) * (walkLaw p z).real (twoSiteEvent z k) :=
          twoSiteEvent_step_le p 0 hp hz k
      _ ≤ (2 * qParam p) * ((1 / (ρ0 - 2 * qParam p)) * ρ0 ^ k) + 1 * ρ0 ^ k :=
          add_le_add
            (mul_le_mul hH0_le ih measureReal_nonneg (by linarith [two_mul_qParam_pos hp1]))
            (mul_le_mul hHz_le hPz measureReal_nonneg zero_le_one)
      _ = (1 / (ρ0 - 2 * qParam p)) * ρ0 ^ (k + 1) := by
          rw [pow_succ]; field_simp [hdiff_pos.ne']; ring

private lemma twoSite_ratio_mono_and_lt_one {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {z : ℤ} (hz : 0 < z) :
    2 * qParam p <
      (2 * qParam p + (hParam p) ^ ((z : ℝ) / 2)) / (1 + (hParam p) ^ ((z : ℝ) / 2)) ∧
    (2 * qParam p + (hParam p) ^ ((z : ℝ) / 2)) / (1 + (hParam p) ^ ((z : ℝ) / 2)) ≤
      (2 * qParam p + (hParam p) ^ (1 / 2 : ℝ)) / (1 + (hParam p) ^ (1 / 2 : ℝ)) ∧
    (2 * qParam p + (hParam p) ^ (1 / 2 : ℝ)) / (1 + (hParam p) ^ (1 / 2 : ℝ)) < 1 := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hh_pos : 0 < hParam p := hParam_pos hp0 hp1
  have hh_lt : hParam p < 1 := hParam_lt_one hp
  have h2q_lt : 2 * qParam p < 1 := two_mul_qParam_lt_one hp
  set r : ℝ := (hParam p) ^ ((z : ℝ) / 2); set r1 : ℝ := (hParam p) ^ (1 / 2 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hh_pos _
  have hr1_pos : 0 < r1 := Real.rpow_pos_of_pos hh_pos _
  have hr_le_r1 : r ≤ r1 := by
    refine Real.rpow_le_rpow_of_exponent_ge hh_pos hh_lt.le ?_
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  refine ⟨by rw [lt_div_iff₀ (by linarith)]; nlinarith,
    by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith,
    by rw [div_lt_one (by linarith)]; linarith⟩

/-- **Two-site local time tail bound** (`CFR2008` Lemma 5.1, `Hu-Song-Zhou-11-4.tex:216-220`,
first inequality, for fixed $z > 0$). -/
theorem exists_prob_totalLocalTimeNat_zero_add_ge_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {z : ℤ} (hz : 0 < z) :
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u →
      (walkLaw0 p).real
          {s : ℕ → ℤ | u ≤ (totalLocalTimeNat s 0 + totalLocalTimeNat s z : ℝ)} ≤
        C * ((2 * qParam p + (hParam p) ^ ((z : ℝ) / 2)) /
          (1 + (hParam p) ^ ((z : ℝ) / 2))) ^ u := by
  set ρ : ℝ := (2 * qParam p + (hParam p) ^ ((z : ℝ) / 2)) / (1 + (hParam p) ^ ((z : ℝ) / 2))
  obtain ⟨h2q_lt_ρ, hρ_le_ρ1, hρ1_lt⟩ := twoSite_ratio_mono_and_lt_one hp hp1 hz
  have hρ_pos : 0 < ρ := by linarith [two_mul_qParam_pos hp1]
  have hρ_lt : ρ < 1 := lt_of_le_of_lt hρ_le_ρ1 hρ1_lt
  refine ⟨1 / (ρ - 2 * qParam p), div_pos zero_lt_one (by linarith), fun u _ ↦ ?_⟩
  rw [show {s : ℕ → ℤ | u ≤ (totalLocalTimeNat s 0 + totalLocalTimeNat s z : ℝ)} =
      twoSiteEvent z ⌈u⌉₊ by
    ext s; simp only [Set.mem_ofPred_eq, twoSiteEvent, ← Nat.cast_add, Nat.ceil_le]]
  refine (twoSite_prob_from_zero_le_of_ge hp hp1 hz le_rfl hρ_lt ⌈u⌉₊).trans
    (mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (by linarith)))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt.le (Nat.le_ceil u)

/-- **Uniform two-site local time tail bound** (`CFR2008` Lemma 5.1,
`Hu-Song-Zhou-11-4.tex:216-220`, second inequality, uniform over all $z > 0$ and $u \ge 0$). -/
theorem exists_prob_totalLocalTimeNat_zero_add_ge_le_uniform {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, ∀ z : ℤ, 0 < z → ∀ u : ℝ, 0 ≤ u →
      (walkLaw0 p).real
          {s : ℕ → ℤ | u ≤ (totalLocalTimeNat s 0 + totalLocalTimeNat s z : ℝ)} ≤
        C * ((2 * qParam p + (hParam p) ^ (1 / 2 : ℝ)) /
          (1 + (hParam p) ^ (1 / 2 : ℝ))) ^ u := by
  set ρ1 : ℝ := (2 * qParam p + (hParam p) ^ (1 / 2 : ℝ)) / (1 + (hParam p) ^ (1 / 2 : ℝ))
  obtain ⟨h2q_lt_ρ1, _, hρ1_lt⟩ := twoSite_ratio_mono_and_lt_one hp hp1 (z := 1) zero_lt_one
  have hρ1_pos : 0 < ρ1 := by linarith [two_mul_qParam_pos hp1]
  refine ⟨1 / (ρ1 - 2 * qParam p), div_pos zero_lt_one (by linarith), fun z hz u _ ↦ ?_⟩
  obtain ⟨_, hρ_le_ρ1, _⟩ := twoSite_ratio_mono_and_lt_one hp hp1 hz
  rw [show {s : ℕ → ℤ | u ≤ (totalLocalTimeNat s 0 + totalLocalTimeNat s z : ℝ)} =
      twoSiteEvent z ⌈u⌉₊ by
    ext s; simp only [Set.mem_ofPred_eq, twoSiteEvent, ← Nat.cast_add, Nat.ceil_le]]
  refine (twoSite_prob_from_zero_le_of_ge hp hp1 hz hρ_le_ρ1 hρ1_lt ⌈u⌉₊).trans
    (mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (by linarith)))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hρ1_pos hρ1_lt.le (Nat.le_ceil u)

/-- **Proposition 2.5** (`pro:2.5`, `Hu-Song-Zhou-11-4.tex:207-229`, pointwise in $z \in
\mathbb{Z}^+$). -/
theorem prop_2_5_prob_totalLocalTimeNat_add_gt_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, ∀ A : ℝ, 0 < A → ∀ n : ℕ, 1 ≤ n → ∀ z : ℤ, 0 < z →
      (walkLaw0 p).real
          {s : ℕ → ℤ |
            2 * lambdaParam p * A * Real.log n <
              (totalLocalTimeNat s 0 + totalLocalTimeNat s z : ℝ)} ≤
        C * (n : ℝ) ^ (-A * (1 + deltaParam p)) := by
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_prob_totalLocalTimeNat_zero_add_ge_le_uniform hp hp1
  set ρ1 : ℝ := (2 * qParam p + (hParam p) ^ (1 / 2 : ℝ)) / (1 + (hParam p) ^ (1 / 2 : ℝ))
  have hp0 : 0 < (p : ℝ) := by linarith
  have hh_pos : 0 < hParam p := hParam_pos hp0 hp1
  have h2q_pos : 0 < 2 * qParam p := two_mul_qParam_pos hp1
  have h2q_lt : 2 * qParam p < 1 := two_mul_qParam_lt_one hp
  have hlog2q_ne : Real.log (2 * qParam p) ≠ 0 := (Real.log_neg h2q_pos h2q_lt).ne
  have hρ1_pos : 0 < ρ1 := by
    dsimp [ρ1]; have := Real.rpow_pos_of_pos hh_pos (1 / 2 : ℝ); positivity
  have hlam_pos : 0 < lambdaParam p := lambdaParam_pos hp hp1
  refine ⟨C, hC_pos, fun A hA n hn z hz ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  set u : ℝ := 2 * lambdaParam p * A * Real.log (n : ℝ)
  have hu_nonneg : 0 ≤ u := by dsimp [u]; positivity
  have hsub : {s : ℕ → ℤ | u < (totalLocalTimeNat s 0 + totalLocalTimeNat s z : ℝ)} ⊆
      {s : ℕ → ℤ | u ≤ (totalLocalTimeNat s 0 + totalLocalTimeNat s z : ℝ)} :=
    fun _ (hs : u < _) ↦ le_of_lt hs
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((hC_bound z hz u hu_nonneg).trans (le_of_eq ?_))
  congr 1; rw [Real.rpow_def_of_pos hρ1_pos, Real.rpow_def_of_pos hn_pos]; congr 1
  dsimp [u, ρ1]; rw [lambdaParam_def, deltaParam_def]; field_simp [hlog2q_ne]; ring

/-- **Proposition 2.5** (`pro:2.5`, `Hu-Song-Zhou-11-4.tex:207-214`, supremum form over
$z \in \mathbb{Z}^+$). -/
theorem prop_2_5_sup_prob_totalLocalTimeNat_add_gt_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, ∀ A : ℝ, 0 < A → ∀ n : ℕ, 1 ≤ n →
      (⨆ z : {z : ℤ // 0 < z},
        (walkLaw0 p).real
          {s : ℕ → ℤ |
            2 * lambdaParam p * A * Real.log n <
              (totalLocalTimeNat s 0 + totalLocalTimeNat s z.1 : ℝ)}) ≤
        C * (n : ℝ) ^ (-A * (1 + deltaParam p)) := by
  obtain ⟨C, hC_pos, hC_bound⟩ := prop_2_5_prob_totalLocalTimeNat_add_gt_le hp hp1
  have : Nonempty {z : ℤ // 0 < z} := ⟨⟨1, zero_lt_one⟩⟩
  refine ⟨C, hC_pos, fun A hA n hn ↦ ciSup_le fun z ↦ hC_bound A hA n hn z.1 z.2⟩

end Papers.arxiv_2511_02316
