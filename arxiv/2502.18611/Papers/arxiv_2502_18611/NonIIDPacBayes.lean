module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohan Zhu, Mesrob I. Ohannessian, and
   Nathan Srebro, "Tight Bounds on the Binomial CDF, and the Minimum of i.i.d Binomials, in
   terms of KL-Divergence", arXiv:2502.18611 (v1), https://arxiv.org/abs/2502.18611v1. Original
   paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2502_18611.BinomialTail

/-!
# Non-IID and Point-Mass PAC-Bayes Concentration for Scaled Binomial Minima

This module formalizes stochastic monotonicity of binomial and scaled-binomial lower tails,
one-sided lower-tail binary Kullback–Leibler divergence `Papers.arxiv_2502_18611.oneSidedKLBits`,
non-independent heterogeneous ($p_i \ge p$) concentration upper bounds for the sample minimum of
scaled binomial random variables, the non-independent identical-marginal ($p_i = p$) two-sided
KL upper bound, the point-mass PAC-Bayes / shared-sample empirical-risk specialization, and
intended-domain counterexamples clarifying the scope of the heterogeneous and dependent bounds.

## Main declarations

- `Papers.arxiv_2502_18611.binomial_real_Iic_anti`,
  `Papers.arxiv_2502_18611.scaledBinomial_real_Iic_anti`:
  stochastic monotonicity of binomial and scaled-binomial lower tails in the success parameter.
- `Papers.arxiv_2502_18611.oneSidedKLBits`, `Papers.arxiv_2502_18611.oneSidedKLBits_nonneg`,
  `Papers.arxiv_2502_18611.continuous_oneSidedKLBits_left`,
  `Papers.arxiv_2502_18611.antitoneOn_oneSidedKLBits_Ici`: one-sided lower-tail base-2 binary KL
  divergence $\mathrm{KL}(\min(z, p) \Vert p)$ and its regularity and monotonicity properties.
- `Papers.arxiv_2502_18611.min_noniid_scaledBinomial_oneSidedKLBits_chernoff`,
  `Papers.arxiv_2502_18611.min_noniid_scaledBinomial_oneSidedKLBits_le`,
  `Papers.arxiv_2502_18611.min_noniid_scaledBinomial_klBits_le_of_le`: non-independent heterogeneous
  ($q_i \ge p$) one-sided concentration bounds for `Papers.arxiv_2502_18611.sampleMin`.
- `Papers.arxiv_2502_18611.min_dependent_ident_scaledBinomial_klBits_le`: two-sided KL
  concentration upper bound for arbitrarily coupled identical-marginal ($q_i = p$) scaled
  binomials.
- `Papers.arxiv_2502_18611.popRisk`, `Papers.arxiv_2502_18611.empRisk`,
  `Papers.arxiv_2502_18611.hasLaw_empRisk`,
  `Papers.arxiv_2502_18611.pacBayes_pointMass_empRisk_oneSidedKLBits_chernoff`,
  `Papers.arxiv_2502_18611.pacBayes_pointMass_empRisk_oneSidedKLBits`: shared-sample empirical-risk
  distribution and point-mass PAC-Bayes uniform concentration over $r$ binary predictors.
- `Papers.arxiv_2502_18611.counterexample_heterogeneous_twoSided_klBits`,
  `Papers.arxiv_2502_18611.counterexample_dependent_ident_sampleMin_lt`: intended-domain
  counterexamples separating one-sided and two-sided statements under heterogeneity and dependence.

## Source correspondence

From `main.tex` (`arXiv:2502.18611v1`):
- Second unlabelled remark (`lines 313–319`), non-independent heterogeneous upper bound:
  `Papers.arxiv_2502_18611.scaledBinomial_real_Iic_anti`,
  `Papers.arxiv_2502_18611.min_noniid_scaledBinomial_oneSidedKLBits_chernoff`,
  `Papers.arxiv_2502_18611.min_noniid_scaledBinomial_oneSidedKLBits_le`,
  `Papers.arxiv_2502_18611.min_noniid_scaledBinomial_klBits_le_of_le`, and
  `Papers.arxiv_2502_18611.min_dependent_ident_scaledBinomial_klBits_le`.
- Second unlabelled remark (`lines 314–318` and footnote 1), empirical error of $r$ predictors and
  uniform-prior point-mass PAC-Bayes interpretation:
  `Papers.arxiv_2502_18611.popRisk`, `Papers.arxiv_2502_18611.empRisk`,
  `Papers.arxiv_2502_18611.hasLaw_empRisk`,
  `Papers.arxiv_2502_18611.pacBayes_pointMass_empRisk_oneSidedKLBits_chernoff`, and
  `Papers.arxiv_2502_18611.pacBayes_pointMass_empRisk_oneSidedKLBits`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2502_18611

/-! ### Stochastic monotonicity of binomial and scaled-binomial lower tails -/

private lemma binomial_real_Iic_eq_sum (n m : ℕ) (p : unitInterval) :
    (ProbabilityTheory.binomial n p).real (Set.Iic m) =
      ∑ k ∈ (Finset.Iic n).filter (· ≤ m),
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  classical
  rw [← integral_indicator_one .of_discrete, ProbabilityTheory.integral_binomial]
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_filter]

private lemma deriv_binomial_cdf_poly {n m : ℕ} (hmn : m < n) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k))
      (-(n : ℝ) * ((n - 1).choose m : ℝ) * x ^ m * (1 - x) ^ (n - 1 - m)) x := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hmn
  have hterm : ∀ k ∈ Finset.range (m + 1),
      HasDerivAt (fun t : ℝ ↦ (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k))
        ((if k = 0 then 0 else (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) * x ^ (k - 1) *
            (1 - x) ^ (n - k)) -
          (n : ℝ) * ((n - 1).choose k : ℝ) * x ^ k * (1 - x) ^ (n - 1 - k)) x := by
    intro k hk
    have hd1 := (hasDerivAt_pow k x).const_mul (n.choose k : ℝ)
    have hd2 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).fun_pow (n - k)
    have hmul := hd1.mul hd2
    have hch2R : ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
      exact_mod_cast (by
        have h1 := Nat.choose_mul_succ_eq (n - 1) k
        rw [Nat.sub_add_cancel hn1] at h1; linarith : (n - k) * n.choose k = n * (n - 1).choose k)
    have hval : (n.choose k : ℝ) * ((k : ℝ) * x ^ (k - 1)) * (1 - x) ^ (n - k) +
        (n.choose k : ℝ) * x ^ k * (((n - k : ℕ) : ℝ) * (1 - x) ^ (n - k - 1) * (0 - 1)) =
        (if k = 0 then 0 else (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) * x ^ (k - 1) *
          (1 - x) ^ (n - k)) -
          (n : ℝ) * ((n - 1).choose k : ℝ) * x ^ k * (1 - x) ^ (n - 1 - k) := by
      rw [show n - k - 1 = n - 1 - k by omega]
      rcases k.eq_zero_or_pos with rfl | hk_pos
      · simp
      · rw [ite_eq_right hk_pos.ne']
        have hch1R : (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
          exact_mod_cast (by
            have h1 := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
            rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hk_pos] at h1; linarith :
              k * n.choose k = n * (n - 1).choose (k - 1))
        linear_combination (x ^ (k - 1) * (1 - x) ^ (n - k)) * hch1R -
          (x ^ k * (1 - x) ^ (n - 1 - k)) * hch2R
    exact hval ▸ hmul
  have htel : ∀ j < n,
      ∑ k ∈ Finset.range (j + 1),
        ((if k = 0 then 0 else (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) * x ^ (k - 1) *
            (1 - x) ^ (n - k)) -
          (n : ℝ) * ((n - 1).choose k : ℝ) * x ^ k * (1 - x) ^ (n - 1 - k)) =
      -(n : ℝ) * ((n - 1).choose j : ℝ) * x ^ j * (1 - x) ^ (n - 1 - j) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; rw [Finset.sum_range_succ, ih (Nat.lt_of_succ_lt hj)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show n - (j + 1) = n - 1 - j by omega]; ring
  exact htel m hmn ▸ HasDerivAt.fun_sum hterm

/-- Increasing the success parameter decreases the cumulative mass of `ProbabilityTheory.binomial`
on `Set.Iic m`. -/
theorem binomial_real_Iic_anti {n m : ℕ} {p q : unitInterval} (hpq : p ≤ q) :
    (ProbabilityTheory.binomial n q).real (Set.Iic m) ≤
      (ProbabilityTheory.binomial n p).real (Set.Iic m) := by
  by_cases hnm : n ≤ m
  · have hfilt : (Finset.Iic n).filter (· ≤ m) = Finset.range (n + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_range]
      exact ⟨fun h ↦ Nat.lt_succ_of_le h.1, fun h ↦ ⟨Nat.le_of_lt_succ h,
        (Nat.le_of_lt_succ h).trans hnm⟩⟩
    have hsum_one : ∀ r : unitInterval,
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (r : ℝ) ^ k * (1 - (r : ℝ)) ^ (n - k) = 1 := by
      intro r
      have hbin := add_pow (r : ℝ) (1 - (r : ℝ)) n
      rw [add_sub_cancel, one_pow] at hbin
      exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans hbin.symm
    rw [binomial_real_Iic_eq_sum, binomial_real_Iic_eq_sum, hfilt, hsum_one, hsum_one]
  · have hmn : m < n := not_le.mp hnm
    have hfilt : (Finset.Iic n).filter (· ≤ m) = Finset.range (m + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_range]
      exact ⟨fun h ↦ Nat.lt_succ_of_le h.2, fun h ↦ ⟨(Nat.le_of_lt_succ h).trans hmn.le,
        Nat.le_of_lt_succ h⟩⟩
    rw [binomial_real_Iic_eq_sum, binomial_real_Iic_eq_sum, hfilt]
    let F : ℝ → ℝ := fun x ↦
      ∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)
    have hanti : AntitoneOn F (Set.Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by unfold F; fun_prop)
        (fun x _ ↦ (deriv_binomial_cdf_poly hmn x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(deriv_binomial_cdf_poly hmn x).deriv]
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
            (Nat.cast_nonneg ((n - 1).choose m))) (pow_nonneg hx.1.le m))
            (pow_nonneg (sub_pos.mpr hx.2).le (n - 1 - m))]
    exact hanti ⟨p.2.1, p.2.2⟩ ⟨q.2.1, q.2.2⟩ hpq

/-- Increasing the success parameter decreases the cumulative distribution function of
`scaledBinomial n` at every threshold `a : ℝ`. -/
theorem scaledBinomial_real_Iic_anti {n : ℕ} {p q : unitInterval} (hpq : p ≤ q) (a : ℝ) :
    (scaledBinomial n q).real (Set.Iic a) ≤ (scaledBinomial n p).real (Set.Iic a) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [scaledBinomial_def, scaledBinomial_def, ProbabilityTheory.binomial_zero,
      ProbabilityTheory.binomial_zero]
  · by_cases ha : a < 0
    · have hfilt : (Finset.Iic n).filter (fun k : ℕ ↦ (k : ℝ) / n ≤ a) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false,
          not_and]
        intro _
        exact not_le.mpr (ha.trans_le (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)))
      rw [scaledBinomial_real_Iic, scaledBinomial_real_Iic, hfilt, Finset.sum_empty,
        Finset.sum_empty]
    · have ha0 : 0 ≤ a := not_lt.mp ha
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hfilt : (Finset.Iic n).filter (fun k : ℕ ↦ (k : ℝ) / n ≤ a) =
          (Finset.Iic n).filter (· ≤ ⌊a * n⌋₊) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Iic, div_le_iff₀ hn_pos,
          Nat.le_floor_iff (mul_nonneg ha0 hn_pos.le)]
      rw [scaledBinomial_real_Iic, scaledBinomial_real_Iic, hfilt, ← binomial_real_Iic_eq_sum,
        ← binomial_real_Iic_eq_sum]
      exact binomial_real_Iic_anti hpq

/-! ### One-sided lower-tail binary KL divergence -/

/-- One-sided lower-tail base-2 binary Kullback–Leibler divergence (in bits), defined by
`klBits (min z p) p`. It equals `klBits z p` when `z ≤ p` and `0` when `p ≤ z`. -/
noncomputable def oneSidedKLBits (z p : ℝ) : ℝ := klBits (min z p) p

theorem oneSidedKLBits_def (z p : ℝ) : oneSidedKLBits z p = klBits (min z p) p := by rfl

@[simp, grind =]
theorem oneSidedKLBits_of_le {z p : ℝ} (h : z ≤ p) : oneSidedKLBits z p = klBits z p := by
  rw [oneSidedKLBits_def, min_eq_left h]

@[simp, grind =]
theorem oneSidedKLBits_of_ge {z p : ℝ} (h : p ≤ z) : oneSidedKLBits z p = 0 := by
  rw [oneSidedKLBits_def, min_eq_right h, klBits_self]

/-- Nonnegativity of `oneSidedKLBits z p` for `0 ≤ z` and `p ∈ (0, 1)`. -/
theorem oneSidedKLBits_nonneg {z p : ℝ} (hz : 0 ≤ z) (hp : p ∈ Set.Ioo 0 1) :
    0 ≤ oneSidedKLBits z p := by
  rw [oneSidedKLBits_def]
  exact klBits_nonneg ⟨le_min hz hp.1.le, (min_le_right z p).trans hp.2.le⟩ hp

/-- Continuity of `z ↦ oneSidedKLBits z p` on `ℝ` for every `p ∈ (0, 1)`. -/
theorem continuous_oneSidedKLBits_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Continuous (fun z ↦ oneSidedKLBits z p) := by
  have hfun : (fun z ↦ oneSidedKLBits z p) = (fun a ↦ klBits a p) ∘ (fun z ↦ min z p) :=
    funext fun z ↦ oneSidedKLBits_def z p
  rw [hfun]
  exact (continuous_klBits_left hp0 hp1).comp (continuous_id.min continuous_const)

/-- Antitonicity of `z ↦ oneSidedKLBits z p` on `[0, ∞)` for `p ∈ (0, 1)`. -/
theorem antitoneOn_oneSidedKLBits_Ici {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    AntitoneOn (fun z ↦ oneSidedKLBits z p) (Set.Ici 0) := by
  intro z₁ hz₁ z₂ hz₂ hle
  dsimp only
  rw [oneSidedKLBits_def, oneSidedKLBits_def]
  exact (strictAntiOn_klBits_Icc_left hp0 hp1).antitoneOn
    ⟨le_min hz₁ hp0.le, min_le_right z₁ p⟩
    ⟨le_min hz₂ hp0.le, min_le_right z₂ p⟩
    (min_le_min_right p hle)

/-! ### Non-independent heterogeneous ($q_i \ge p$) concentration upper bounds -/

private lemma prob_oneSidedKLBits_sampleMin_le_of_threshold
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n r : ℕ} {p : unitInterval}
    {q : Fin r → unitInterval} {τ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hτ0 : 0 ≤ τ)
    (hpq : ∀ i, p ≤ q i) (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n (q i)) P) :
    1 - (r : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * τ) ≤
      P.real {ω | oneSidedKLBits (sampleMin X ω) p ≤ τ} := by
  have _ : IsProbabilityMeasure P := (hLaw ⟨0, hr⟩).isProbabilityMeasure
  have hae_Z : ∀ᵐ ω ∂P, sampleMin X ω ∈ Set.Icc (0 : ℝ) 1 := ae_sampleMin_mem_Icc hn hr hLaw
  have hm_Z : AEMeasurable (sampleMin X) P := aemeasurable_sampleMin fun i ↦ (hLaw i).aemeasurable
  have hnull : NullMeasurableSet {ω | oneSidedKLBits (sampleMin X ω) p ≤ τ} P :=
    ((continuous_oneSidedKLBits_left hp0 hp1).measurable.comp_aemeasurable
      hm_Z).nullMeasurableSet_preimage measurableSet_Iic
  rcases hτ0.eq_or_lt with rfl | hτ_pos
  · rw [mul_zero, Real.rpow_zero, mul_one]
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith [measureReal_nonneg (μ := P) (s := {ω | oneSidedKLBits (sampleMin X ω) p ≤ 0})]
  · by_cases hτ_kl0 : τ ≤ klBits 0 p
    · obtain ⟨a, ⟨ha0, hap⟩, ha_eq⟩ := exists_klBits_eq_of_mem_Ioc hp0 hp1 hτ_pos hτ_kl0
      have hcompl_eq : {ω | ¬oneSidedKLBits (sampleMin X ω) p ≤ τ} ≤ᵐ[P]
          {ω | sampleMin X ω < a} := by
        filter_upwards [hae_Z] with ω hω hnot
        have hgt : τ < oneSidedKLBits (sampleMin X ω) p := not_le.mp hnot
        by_contra! hge
        have hle : oneSidedKLBits (sampleMin X ω) p ≤ oneSidedKLBits a p :=
          antitoneOn_oneSidedKLBits_Ici hp0 hp1 ha0 hω.1 hge
        rw [oneSidedKLBits_of_le hap.le, ha_eq] at hle
        exact hgt.not_ge hle
      have hprob_lt : P.real {ω | sampleMin X ω < a} ≤
          (r : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * τ) := by
        have hsub : {ω | sampleMin X ω < a} ⊆ ⋃ i : Fin r, {ω | X i ω ≤ a} := by
          intro ω hω
          obtain ⟨i, hi⟩ := (sampleMin_lt_iff hr).mp hω
          exact Set.mem_iUnion.mpr ⟨i, hi.le⟩
        have hunion : P.real {ω | sampleMin X ω < a} ≤ ∑ i : Fin r, P.real {ω | X i ω ≤ a} :=
          (measureReal_mono (μ := P) hsub).trans (measureReal_iUnion_fintype_le _)
        have hterm : ∀ i : Fin r, P.real {ω | X i ω ≤ a} ≤ (2 : ℝ) ^ (-(n : ℝ) * τ) := by
          intro i
          rw [(hLaw i).measureReal_eq measurableSet_Iic,
            show {x : ℝ | x ≤ a} = Set.Iic a from rfl]
          refine (scaledBinomial_real_Iic_anti (hpq i) a).trans ?_
          have hch := prob_scaledBinomial_le_upper_chernoff hn hp0 hp1 ha0 hap.le
            (HasLaw.id (μ := scaledBinomial n p))
          rwa [ha_eq, show ({ω : ℝ | id ω ≤ a} : Set ℝ) = Set.Iic a from rfl] at hch
        refine hunion.trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_)
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hcompl : P.real {ω | ¬oneSidedKLBits (sampleMin X ω) p ≤ τ} =
          1 - P.real {ω | oneSidedKLBits (sampleMin X ω) p ≤ τ} := by
        simpa only [Set.compl_ofPred, probReal_univ] using measureReal_compl₀ (μ := P) hnull
      have hmono_ae : P.real {ω | ¬oneSidedKLBits (sampleMin X ω) p ≤ τ} ≤
          P.real {ω | sampleMin X ω < a} := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hcompl_eq)
      linarith
    · have hkl0_lt : klBits 0 p < τ := not_le.mp hτ_kl0
      have hae_hold : ∀ᵐ ω ∂P, oneSidedKLBits (sampleMin X ω) p ≤ τ := by
        filter_upwards [hae_Z] with ω hω
        have h0 : oneSidedKLBits (sampleMin X ω) p ≤ oneSidedKLBits 0 p :=
          antitoneOn_oneSidedKLBits_Ici hp0 hp1 le_rfl hω.1 hω.1
        rw [oneSidedKLBits_of_le hp0.le] at h0
        exact h0.trans hkl0_lt.le
      have hprob_one : P.real {ω | oneSidedKLBits (sampleMin X ω) p ≤ τ} = 1 := by
        have hcongr : {ω | oneSidedKLBits (sampleMin X ω) p ≤ τ} =ᵐ[P] Set.univ := by
          filter_upwards [hae_hold] with ω hω
          exact ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ hω⟩
        rw [measureReal_congr hcongr, probReal_univ]
      have hrpow_nonneg : 0 ≤ (r : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * τ) := by positivity
      linarith

/-- Tight Chernoff / point-mass PAC-Bayes one-sided concentration upper bound for the minimum of
$r$ scaled binomial random variables with arbitrary dependence and heterogeneous marginals
$q_i \ge p$: for $\delta \in (0, 1]$, with probability at least $1 - \delta$,
$\mathrm{KL}(\min(Z, p) \Vert p) \le (\log_2 r + \log_2 (1 / \delta)) / n$. -/
theorem min_noniid_scaledBinomial_oneSidedKLBits_chernoff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n r : ℕ} {p : unitInterval}
    {q : Fin r → unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hpq : ∀ i, p ≤ q i)
    (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n (q i)) P) :
    1 - δ ≤ P.real {ω |
      oneSidedKLBits (sampleMin X ω) p ≤
        (Real.logb 2 r + Real.logb 2 (1 / δ)) / n} := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  set τ : ℝ := (Real.logb 2 r + Real.logb 2 (1 / δ)) / n
  have hτ0 : 0 ≤ τ := div_nonneg
    (add_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hr))
      (Real.logb_nonneg one_lt_two ((one_le_div hδ0).mpr hδ1))) hn_pos.le
  have hrpow : (r : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * τ) = δ := by
    have hnt : -(n : ℝ) * τ = Real.logb 2 (δ / r) := by
      dsimp [τ]
      rw [Real.logb_div hδ0.ne' hr_pos.ne', one_div, Real.logb_inv]
      field_simp [hn_pos.ne']; ring
    rw [hnt, Real.rpow_logb zero_lt_two (by norm_num) (div_pos hδ0 hr_pos),
      mul_div_cancel₀ _ hr_pos.ne']
  have hmain := prob_oneSidedKLBits_sampleMin_le_of_threshold hn hr hp0 hp1 hτ0 hpq hLaw
  rwa [hrpow] at hmain

/-- Asymmetric confidence-parameter one-sided concentration upper bound for the minimum of $r$
scaled binomial random variables with arbitrary dependence and heterogeneous marginals $q_i \ge p$:
for $\delta \in (0, 1)$, with probability at least $1 - \delta / 2$,
$\mathrm{KL}(\min(Z, p) \Vert p) \le (\log_2 r + \Delta_{\mathrm{upper}}(\delta, n)) / n$. -/
theorem min_noniid_scaledBinomial_oneSidedKLBits_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n r : ℕ} {p : unitInterval}
    {q : Fin r → unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hpq : ∀ i, p ≤ q i)
    (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n (q i)) P) :
    1 - δ / 2 ≤ P.real {ω |
      oneSidedKLBits (sampleMin X ω) p ≤
        (Real.logb 2 r + klDeltaUpper δ n) / n} := by
  have _ : IsProbabilityMeasure P := (hLaw ⟨0, hr⟩).isProbabilityMeasure
  have hchern := min_noniid_scaledBinomial_oneSidedKLBits_chernoff hn hr hp0 hp1
    (half_pos hδ0) (by linarith : δ / 2 ≤ 1) hpq hLaw
  refine hchern.trans (measureReal_mono (μ := P) fun ω hω ↦ ?_)
  change oneSidedKLBits (sampleMin X ω) p ≤ (Real.logb 2 r + klDeltaUpper δ n) / n
  refine (hω : oneSidedKLBits (sampleMin X ω) p ≤ _).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [klDeltaUpper_def]
  linarith [Real.logb_nonneg one_lt_two
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)]

/-- Implication-form lower-tail concentration upper bound for the minimum of $r$ scaled binomial
random variables with arbitrary dependence and heterogeneous marginals $q_i \ge p$: for
$\delta \in (0, 1)$, with probability at least $1 - \delta$, whenever $Z \le p$ one has
$\mathrm{KL}(Z \Vert p) \le (\log_2 r + \Delta(\delta, p, n)) / n$. -/
theorem min_noniid_scaledBinomial_klBits_le_of_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n r : ℕ} {p : unitInterval}
    {q : Fin r → unitInterval} {δ : ℝ} {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hpq : ∀ i, p ≤ q i)
    (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n (q i)) P) :
    1 - δ ≤ P.real {ω | sampleMin X ω ≤ p →
      klBits (sampleMin X ω) p ≤ (Real.logb 2 r + klDelta δ p n) / n} := by
  have _ : IsProbabilityMeasure P := (hLaw ⟨0, hr⟩).isProbabilityMeasure
  have h1 := min_noniid_scaledBinomial_oneSidedKLBits_le hn hr hp0 hp1 hδ0 hδ1 hpq hLaw
  have hsub : {ω | oneSidedKLBits (sampleMin X ω) p ≤ (Real.logb 2 r + klDeltaUpper δ n) / n} ⊆
      {ω | sampleMin X ω ≤ p →
        klBits (sampleMin X ω) p ≤ (Real.logb 2 r + klDelta δ p n) / n} := by
    intro ω hω hle
    have hω' : oneSidedKLBits (sampleMin X ω) p ≤ (Real.logb 2 r + klDeltaUpper δ n) / n := hω
    rw [oneSidedKLBits_of_le hle] at hω'
    exact hω'.trans (div_le_div_of_nonneg_right
      (add_le_add_right (klDeltaUpper_le_klDelta δ p n) _) (Nat.cast_nonneg n))
  linarith [measureReal_mono (μ := P) hsub]

/-! ### Non-independent identical-marginal ($q_i = p$) two-sided KL upper bound -/

/-- Two-sided KL concentration upper bound for the minimum of $r$ identically distributed scaled
binomial random variables without any independence assumption: when every coordinate $X_i$ has
marginal law `scaledBinomial n p` and $\Delta(\delta, p, n) < \log_2 r$, with probability at least
$1 - \delta$,
$\mathrm{KL}(Z \Vert p) \le (\log_2 r + \Delta_{\mathrm{upper}}(\delta, n)) / n$. -/
theorem min_dependent_ident_scaledBinomial_klBits_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n r : ℕ} {p : unitInterval} {δ : ℝ}
    {X : Fin r → Ω → ℝ}
    (hn : 0 < n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hLaw : ∀ i, HasLaw (X i) (scaledBinomial n p) P)
    (hΔ : klDelta δ p n < Real.logb 2 r) :
    1 - δ ≤ P.real {ω |
      klBits (sampleMin X ω) p ≤ (Real.logb 2 r + klDeltaUpper δ n) / n} := by
  have hr : 0 < r := pos_of_klDelta_lt_logb hδ0 hδ1 hΔ
  have _ : IsProbabilityMeasure P := (hLaw ⟨0, hr⟩).isProbabilityMeasure
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set τ : ℝ := (Real.logb 2 r + klDeltaUpper δ n) / n
  have hτ_pos : 0 < τ := div_pos (by
    linarith [one_lt_klDeltaUpper (n := n) hδ0 hδ1,
      Real.logb_nonneg one_lt_two (by exact_mod_cast hr : (1 : ℝ) ≤ r)]) hn_pos
  have hae_Z : ∀ᵐ ω ∂P, sampleMin X ω ∈ Set.Icc (0 : ℝ) 1 := ae_sampleMin_mem_Icc hn hr hLaw
  have hm_Z : AEMeasurable (sampleMin X) P := aemeasurable_sampleMin fun i ↦ (hLaw i).aemeasurable
  have hnull_goal : NullMeasurableSet {ω | klBits (sampleMin X ω) p ≤ τ} P :=
    ((continuous_klBits_left hp0 hp1).measurable.comp_aemeasurable
      hm_Z).nullMeasurableSet_preimage measurableSet_Iic
  let E_low : Set Ω := {ω | τ < oneSidedKLBits (sampleMin X ω) p}
  let E_high : Set Ω := {ω | (p : ℝ) < sampleMin X ω ∧ τ < klBits (sampleMin X ω) p}
  have hlow_le : P.real E_low ≤ δ / 2 := by
    have hnull_low : NullMeasurableSet {ω | oneSidedKLBits (sampleMin X ω) p ≤ τ} P :=
      ((continuous_oneSidedKLBits_left hp0 hp1).measurable.comp_aemeasurable
        hm_Z).nullMeasurableSet_preimage measurableSet_Iic
    have h1 := min_noniid_scaledBinomial_oneSidedKLBits_le hn hr hp0 hp1 hδ0 hδ1
      (fun _ ↦ le_rfl) hLaw
    have hcompl : P.real E_low = 1 - P.real {ω | oneSidedKLBits (sampleMin X ω) p ≤ τ} := by
      simpa only [E_low, Set.compl_ofPred, not_le, probReal_univ] using
        measureReal_compl₀ (μ := P) hnull_low
    linarith
  have hhigh_le : P.real E_high ≤ δ / 2 := by
    by_cases hτ_kl1 : τ ≤ klBits 1 p
    · have hmem : τ ∈ Set.Icc (klBits p p) (klBits 1 p) := by
        rw [klBits_self]; exact ⟨hτ_pos.le, hτ_kl1⟩
      obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc hp1.le
        (continuous_klBits_left hp0 hp1).continuousOn hmem
      have hb_eq' : klBits b p = τ := hb_eq
      have hsub_ae : E_high ≤ᵐ[P] {ω | b ≤ X ⟨0, hr⟩ ω} := by
        filter_upwards [hae_Z] with ω hω ⟨hpZ, hτZ⟩
        have hb_lt_Z : b < sampleMin X ω := by
          by_contra! hZb
          have hle : klBits (sampleMin X ω) p ≤ klBits b p :=
            (strictMonoOn_klBits_Icc_right hp0 hp1).monotoneOn
              ⟨hpZ.le, hω.2⟩ hb_mem hZb
          rw [hb_eq'] at hle
          exact hτZ.not_ge hle
        exact ((lt_sampleMin_iff hr).mp hb_lt_Z ⟨0, hr⟩).le
      have hmono : P.real E_high ≤ P.real {ω | b ≤ X ⟨0, hr⟩ ω} := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
      have hchern := prob_scaledBinomial_ge_upper_chernoff hn hp0 hp1 hb_mem.1 hb_mem.2
        (hLaw ⟨0, hr⟩)
      have hrpow_le : (2 : ℝ) ^ (-(n : ℝ) * klBits b p) ≤ δ / 2 := by
        rw [hb_eq']
        have hnt : -(n : ℝ) * τ = -(Real.logb 2 r + klDeltaUpper δ n) := by
          dsimp [τ]; field_simp [hn_pos.ne']
        have hexp_le : -(Real.logb 2 r + klDeltaUpper δ n) ≤ -Real.logb 2 (1 / (δ / 2)) := by
          rw [klDeltaUpper_def]
          linarith [Real.logb_nonneg one_lt_two (by exact_mod_cast hr : (1 : ℝ) ≤ r),
            Real.logb_nonneg one_lt_two
              (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)]
        have hval : (2 : ℝ) ^ (-Real.logb 2 (1 / (δ / 2))) = δ / 2 := by
          rw [one_div, Real.logb_inv, neg_neg,
            Real.rpow_logb zero_lt_two (by norm_num) (half_pos hδ0)]
        rw [hnt, ← hval]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      exact hmono.trans (hchern.trans hrpow_le)
    · have hkl1_lt : klBits 1 p < τ := not_le.mp hτ_kl1
      have hzero : E_high =ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [hae_Z] with ω hω
        simp only [E_high, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hpZ
        have hle : klBits (sampleMin X ω) p ≤ klBits 1 p :=
          (strictMonoOn_klBits_Icc_right hp0 hp1).monotoneOn
            ⟨hpZ.le, hω.2⟩ ⟨hp1.le, le_rfl⟩ hω.2
        exact not_lt.mpr (hle.trans hkl1_lt.le)
      rw [measureReal_congr hzero, measureReal_empty]
      exact (half_pos hδ0).le
  have hcompl_sub : {ω | ¬klBits (sampleMin X ω) p ≤ τ} ⊆ E_low ∪ E_high := by
    intro ω hω
    have hgt : τ < klBits (sampleMin X ω) p := not_le.mp hω
    rcases le_or_gt (sampleMin X ω) p with hZp | hpZ
    · left
      change τ < oneSidedKLBits (sampleMin X ω) p
      rwa [oneSidedKLBits_of_le hZp]
    · exact Or.inr ⟨hpZ, hgt⟩
  have hcompl_le : P.real {ω | ¬klBits (sampleMin X ω) p ≤ τ} ≤ δ := by
    have hunion := (measureReal_mono (μ := P) hcompl_sub).trans (measureReal_union_le E_low E_high)
    linarith
  have hcompl_eq : P.real {ω | ¬klBits (sampleMin X ω) p ≤ τ} =
      1 - P.real {ω | klBits (sampleMin X ω) p ≤ τ} := by
    simpa only [Set.compl_ofPred, probReal_univ] using measureReal_compl₀ (μ := P) hnull_goal
  linarith

/-! ### Shared-sample empirical risk and point-mass PAC-Bayes specialization -/

/-- Population binary error rate $D(\{x \mid \ell(x) = \mathrm{true}\}) \in [0, 1]$ of a binary
loss $\ell : \mathcal{X} \to \mathrm{Bool}$ under a probability measure $D$ on $\mathcal{X}$. -/
noncomputable def popRisk {𝒳 : Type*} [MeasurableSpace 𝒳] (D : Measure 𝒳)
    [IsProbabilityMeasure D] (ℓ : 𝒳 → Bool) : unitInterval :=
  ⟨D.real {x | ℓ x = true}, measureReal_nonneg, measureReal_le_one⟩

theorem popRisk_def {𝒳 : Type*} [MeasurableSpace 𝒳] (D : Measure 𝒳)
    [IsProbabilityMeasure D] (ℓ : 𝒳 → Bool) :
    popRisk D ℓ = ⟨D.real {x | ℓ x = true}, measureReal_nonneg, measureReal_le_one⟩ := by rfl

@[simp, grind =]
theorem coe_popRisk {𝒳 : Type*} [MeasurableSpace 𝒳] (D : Measure 𝒳)
    [IsProbabilityMeasure D] (ℓ : 𝒳 → Bool) :
    (popRisk D ℓ : ℝ) = D.real {x | ℓ x = true} := by rfl

/-- Empirical binary error rate $\frac{1}{n} \sum_{j=1}^n \mathbf{1}\{\ell(S_j) = \mathrm{true}\}$
of $\ell : \mathcal{X} \to \mathrm{Bool}$ on a sample $S : \mathrm{Fin}\,n \to \mathcal{X}$. -/
noncomputable def empRisk {𝒳 : Type*} {n : ℕ} (ℓ : 𝒳 → Bool) (S : Fin n → 𝒳) : ℝ :=
  (∑ j : Fin n, if ℓ (S j) then (1 : ℝ) else 0) / n

theorem empRisk_def {𝒳 : Type*} {n : ℕ} (ℓ : 𝒳 → Bool) (S : Fin n → 𝒳) :
    empRisk ℓ S = (∑ j : Fin n, if ℓ (S j) then (1 : ℝ) else 0) / n := by rfl

private lemma map_eq_bernoulliMeasure_popRisk {𝒳 : Type*} [MeasurableSpace 𝒳] (D : Measure 𝒳)
    [IsProbabilityMeasure D] {ℓ : 𝒳 → Bool} (hℓ : Measurable ℓ) :
    D.map ℓ = ProbabilityTheory.bernoulliMeasure true false (popRisk D ℓ) := by
  have hS : MeasurableSet {x : 𝒳 | ℓ x = true} := (measurableSet_singleton true).preimage hℓ
  refine ProbabilityTheory.eq_bernoulliMeasure
    (fun s hs ht hf ↦ by
      rw [Measure.map_apply hℓ hs, show ℓ ⁻¹' s = Set.univ by
        ext x; cases h : ℓ x <;> simp [h, ht, hf], measure_univ])
    (fun s hs ht hf ↦ by
      rw [Measure.map_apply hℓ hs, show ℓ ⁻¹' s = {x | ℓ x = true} by
        ext x; cases h : ℓ x <;> simp [h, ht, hf], ENNReal.coe_nnreal_eq,
        unitInterval.coe_toNNReal, coe_popRisk, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top D _)])
    (fun s hs ht hf ↦ by
      rw [Measure.map_apply hℓ hs, show ℓ ⁻¹' s = ({x | ℓ x = true})ᶜ by
        ext x; cases h : ℓ x <;> simp [h, ht, hf], ENNReal.coe_nnreal_eq,
        unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, coe_popRisk, ← probReal_univ (μ := D),
        ← measureReal_compl hS, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top D _)])
    (fun s hs ht hf ↦ by
      rw [Measure.map_apply hℓ hs, show ℓ ⁻¹' s = ∅ by
        ext x; cases h : ℓ x <;> simp [h, ht, hf], measure_empty])

/-- Under the i.i.d. product sample measure $D^n$, the empirical risk `empRisk ℓ` of any
measurable binary loss $\ell : \mathcal{X} \to \mathrm{Bool}$ has law
`scaledBinomial n (popRisk D ℓ)` (for $0 < n$). -/
theorem hasLaw_empRisk {𝒳 : Type*} [MeasurableSpace 𝒳] (D : Measure 𝒳)
    [IsProbabilityMeasure D] {n : ℕ} {ℓ : 𝒳 → Bool} (hn : 0 < n) (hℓ : Measurable ℓ) :
    HasLaw (empRisk (n := n) ℓ) (scaledBinomial n (popRisk D ℓ))
      (Measure.pi fun _ : Fin n ↦ D) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hΦ_meas : Measurable (fun (S : Fin n → 𝒳) (j : Fin n) ↦ ℓ (S j)) :=
    Measurable.of_eval fun j ↦ hℓ.comp (measurable_pi_apply j)
  refine (hasLaw_empiricalMean_bernoulli n (popRisk D ℓ)).comp ⟨hΦ_meas.aemeasurable, ?_⟩
  rw [Measure.pi_map_pi fun _ ↦ hℓ.aemeasurable]
  simp_rw [map_eq_bernoulliMeasure_popRisk D hℓ]

/-- Point-mass PAC-Bayes / Chernoff uniform one-sided concentration bound for the minimum
empirical risk over $r$ binary predictors evaluated on a shared i.i.d. sample $S \sim D^n$: when
every predictor has population risk at least $p \in (0, 1)$, with probability at least
$1 - \delta$ ($\delta \in (0, 1]$),
$\mathrm{KL}(\min(\min_i \hat{L}_S(i), p) \Vert p) \le (\log_2 r + \log_2 (1 / \delta)) / n$. -/
theorem pacBayes_pointMass_empRisk_oneSidedKLBits_chernoff
    {𝒳 : Type*} [MeasurableSpace 𝒳] (D : Measure 𝒳) [IsProbabilityMeasure D]
    {n r : ℕ} {p : unitInterval} {δ : ℝ} {loss : Fin r → 𝒳 → Bool}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hMeas : ∀ i, Measurable (loss i))
    (hRisk : ∀ i, p ≤ popRisk D (loss i)) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {S |
      oneSidedKLBits (sampleMin (fun i ↦ empRisk (loss i)) S) p ≤
        (Real.logb 2 r + Real.logb 2 (1 / δ)) / n} :=
  min_noniid_scaledBinomial_oneSidedKLBits_chernoff hn hr hp0 hp1 hδ0 hδ1 hRisk
    (fun i ↦ hasLaw_empRisk D hn (hMeas i))

/-- Point-mass PAC-Bayes uniform one-sided concentration bound in confidence-parameter form for
the minimum empirical risk over $r$ binary predictors evaluated on a shared i.i.d. sample
$S \sim D^n$: when every predictor has population risk at least $p \in (0, 1)$ and
$\delta \in (0, 1)$, with probability at least $1 - \delta / 2$,
$\mathrm{KL}(\min(\min_i \hat{L}_S(i), p) \Vert p) \le
  (\log_2 r + \Delta_{\mathrm{upper}}(\delta, n)) / n$. -/
theorem pacBayes_pointMass_empRisk_oneSidedKLBits
    {𝒳 : Type*} [MeasurableSpace 𝒳] (D : Measure 𝒳) [IsProbabilityMeasure D]
    {n r : ℕ} {p : unitInterval} {δ : ℝ} {loss : Fin r → 𝒳 → Bool}
    (hn : 0 < n) (hr : 0 < r) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hMeas : ∀ i, Measurable (loss i))
    (hRisk : ∀ i, p ≤ popRisk D (loss i)) :
    1 - δ / 2 ≤ (Measure.pi fun _ : Fin n ↦ D).real {S |
      oneSidedKLBits (sampleMin (fun i ↦ empRisk (loss i)) S) p ≤
        (Real.logb 2 r + klDeltaUpper δ n) / n} :=
  min_noniid_scaledBinomial_oneSidedKLBits_le hn hr hp0 hp1 hδ0 hδ1 hRisk
    (fun i ↦ hasLaw_empRisk D hn (hMeas i))

/-! ### Intended-domain counterexamples for heterogeneous and dependent extensions -/

/-- Under independent heterogeneous scaled binomial marginals
$X_i \sim \frac{1}{n}\mathrm{Bin}(n, q)$ with $0 < p < q < 1$ ($n = 3$, $r = 1025$, $p = 1 / 128$,
$q = 1 - 1 / 16384$, $\delta = 1 / 2$) satisfying $\Delta(\delta, p, n) < \log_2 r$ and
$(\log_2 r - \Delta(\delta, p, n)) / n \le \mathrm{KL}(0 \Vert p)$, both the strict lower-side
event $Z < p$ and the unguarded two-sided inequality
$\mathrm{KL}(Z \Vert p) \le (\log_2 r + \Delta(\delta, p, n)) / n$ occur with probability strictly
less than $1 - \delta$. -/
theorem counterexample_heterogeneous_twoSided_klBits :
    let p : unitInterval := ⟨1 / 128, by constructor <;> norm_num⟩
    let q : unitInterval := ⟨1 - 1 / 16384, by constructor <;> norm_num⟩
    let P : Measure (Fin 1025 → ℝ) := Measure.pi fun _ : Fin 1025 ↦ scaledBinomial 3 q
    let X : Fin 1025 → (Fin 1025 → ℝ) → ℝ := fun i ω ↦ ω i
    (0 < (3 : ℕ) ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < 1 ∧
        0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
      (ProbabilityTheory.iIndepFun X P ∧
        ∀ i : Fin 1025, ProbabilityTheory.HasLaw (X i) (scaledBinomial 3 q) P) ∧
      klDelta (1 / 2) p 3 < Real.logb 2 1025 ∧
      (Real.logb 2 1025 - klDelta (1 / 2) p 3) / 3 ≤ klBits 0 p ∧
      P.real {ω | sampleMin X ω < p} < 1 - 1 / 2 ∧
      P.real {ω | klBits (sampleMin X ω) p ≤ (Real.logb 2 1025 + klDelta (1 / 2) p 3) / 3} <
        1 - 1 / 2 := by
  intro p q P X
  have hp_val : (p : ℝ) = 1 / 128 := rfl
  have hq_val : (q : ℝ) = 1 - 1 / 16384 := rfl
  have hlog2_pow : ∀ k : ℕ, Real.logb 2 ((2 : ℝ) ^ k) = k := fun k ↦ by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hstand : 0 < (3 : ℕ) ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < 1 ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by rw [hp_val, hq_val]; norm_num
  have hindep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin 1025 ↦ (id : ℝ → ℝ))
      (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ i : Fin 1025, ProbabilityTheory.HasLaw (X i) (scaledBinomial 3 q) P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 1025 ↦ scaledBinomial 3 q) i).hasLaw
  have hDelta_eq : klDelta (1 / 2) p 3 = 10 := by
    rw [klDelta_def, hp_val, show (1 / ((1 / 2 : ℝ) / 2)) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      show (((3 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ (2 : ℕ) by norm_num, hlog2_pow,
      max_eq_right (Real.logb_nonpos one_lt_two (by norm_num) (by norm_num))]; norm_num
  have hlog1024 : Real.logb 2 1024 = 10 := by
    rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, hlog2_pow]; norm_num
  have hDelta_lt : klDelta (1 / 2) p 3 < Real.logb 2 1025 := by
    rw [hDelta_eq, ← hlog1024]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  have hno_sat : (Real.logb 2 1025 - klDelta (1 / 2) p 3) / 3 ≤ klBits 0 p := by
    rw [hDelta_eq, klBits_zero_left, hp_val,
      show (1 - (1 / 128 : ℝ)) = (128 / 127 : ℝ)⁻¹ by norm_num, Real.logb_inv, neg_neg,
      ← hlog1024, ← Real.logb_div (by norm_num) (by norm_num), div_le_iff₀ (by norm_num),
      show Real.logb 2 (128 / 127) * 3 = Real.logb 2 ((128 / 127 : ℝ) ^ (3 : ℕ)) by
        rw [Real.logb_pow]; ring]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
  let E : Set (Fin 1025 → ℝ) := Set.univ.pi fun _ : Fin 1025 ↦ ({1} : Set ℝ)
  have hr_pos : 0 < 1025 := Nat.succ_pos 1024
  have hE_prob : 1 / 2 < P.real E := by
    have hP_E : P.real E = (1 - 1 / 16384 : ℝ) ^ (3 * 1025) := by
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      have hsing : ((scaledBinomial 3 q) {1}).toReal = (1 - 1 / 16384 : ℝ) ^ 3 := by
        rw [← measureReal_def, scaledBinomial_real_one (by decide) q, hq_val]
      simp_rw [hsing, Finset.prod_const, Finset.card_fin, ← pow_mul]
    rw [hP_E]
    refine (show (1 / 2 : ℝ) < 1 + ((3 * 1025 : ℕ) : ℝ) * ((1 - 1 / 16384 : ℝ) - 1) by
      push_cast; norm_num).trans_le
      (one_add_mul_sub_le_pow (a := (1 - 1 / 16384 : ℝ)) (by norm_num) (3 * 1025))
  have hZ_on_E : ∀ ω ∈ E, sampleMin X ω = 1 := fun ω hω ↦
    le_antisymm
      ((sampleMin_le_iff hr_pos).mpr ⟨⟨0, hr_pos⟩,
        (Set.mem_singleton_iff.mp (hω _ trivial)).le⟩)
      ((le_sampleMin_iff hr_pos).mpr fun i ↦ (Set.mem_singleton_iff.mp (hω i trivial)).ge)
  have hfail_lt : P.real {ω | sampleMin X ω < p} < 1 - 1 / 2 := by
    have hdisj : Disjoint E {ω | sampleMin X ω < p} :=
      Set.disjoint_left.mpr fun ω hωE (h1 : sampleMin X ω < 1 / 128) ↦ by
        rw [hZ_on_E ω hωE] at h1; norm_num at h1
    have hmeas_lt : MeasurableSet {ω | sampleMin X ω < p} :=
      measurableSet_lt (measurable_sampleMin fun i ↦ measurable_pi_apply i) measurable_const
    linarith [(measureReal_union (μ := P) hdisj hmeas_lt).symm.trans_le measureReal_le_one]
  have hfail_kl :
      P.real {ω | klBits (sampleMin X ω) p ≤ (Real.logb 2 1025 + klDelta (1 / 2) p 3) / 3} <
        1 - 1 / 2 := by
    have hkl1 : klBits 1 p = 7 := by
      rw [klBits_one_left, hp_val, show (1 / 128 : ℝ) = ((2 : ℝ) ^ (7 : ℕ))⁻¹ by norm_num,
        Real.logb_inv, neg_neg, hlog2_pow]; norm_num
    have hthresh_lt : (Real.logb 2 1025 + klDelta (1 / 2) p 3) / 3 < 7 := by
      rw [hDelta_eq, div_lt_iff₀ (by norm_num)]
      have hlt2048 : Real.logb 2 1025 < 11 := by
        have h11 : Real.logb 2 2048 = 11 := by
          rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, hlog2_pow]; norm_num
        rw [← h11]
        exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
      linarith
    have hdisj : Disjoint E
        {ω | klBits (sampleMin X ω) p ≤ (Real.logb 2 1025 + klDelta (1 / 2) p 3) / 3} :=
      Set.disjoint_left.mpr fun ω hωE
          (hle' : klBits (sampleMin X ω) p ≤ (Real.logb 2 1025 + klDelta (1 / 2) p 3) / 3) ↦ by
        rw [hZ_on_E ω hωE, hkl1] at hle'; linarith
    have hmeas_kl : MeasurableSet
        {ω | klBits (sampleMin X ω) p ≤ (Real.logb 2 1025 + klDelta (1 / 2) p 3) / 3} :=
      ((continuous_klBits_left hstand.2.1 hstand.2.2.1).measurable.comp
        (measurable_sampleMin fun i ↦ measurable_pi_apply i)) measurableSet_Iic
    linarith [(measureReal_union (μ := P) hdisj hmeas_kl).symm.trans_le measureReal_le_one]
  exact ⟨hstand, ⟨hindep, hlaw⟩, hDelta_lt, hno_sat, hfail_lt, hfail_kl⟩

/-- Under comonotonic (identical-copy) scaled binomial coordinates $X_i(\omega) = \omega$ with
identical marginal law `scaledBinomial 1 (1 / 2)` ($n = 1$, $r = 256$, $p = 1 / 2$,
$\delta = 1 / 4$) satisfying $\Delta(\delta, p, n) < \log_2 r$ and
$(\log_2 r - \Delta(\delta, p, n)) / n \le \mathrm{KL}(0 \Vert p)$, the two-sided KL upper bound
$\mathrm{KL}(Z \Vert p) \le (\log_2 r + \Delta_{\mathrm{upper}}(\delta, n)) / n$ holds with
probability at least $1 - \delta$, whereas the strict lower-side event $Z < p$ has probability
$1 / 2 < 1 - \delta$. -/
theorem counterexample_dependent_ident_sampleMin_lt :
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let P : Measure ℝ := scaledBinomial 1 p
    let X : Fin 256 → ℝ → ℝ := fun _ ω ↦ ω
    (∀ i : Fin 256, ProbabilityTheory.HasLaw (X i) (scaledBinomial 1 p) P) ∧
      klDelta (1 / 4) p 1 < Real.logb 2 256 ∧
      (Real.logb 2 256 - klDelta (1 / 4) p 1) / (1 : ℕ) ≤ klBits 0 p ∧
      1 - 1 / 4 ≤ P.real {ω |
        klBits (sampleMin X ω) p ≤ (Real.logb 2 256 + klDeltaUpper (1 / 4) 1) / (1 : ℕ)} ∧
      P.real {ω | sampleMin X ω < p} < 1 - 1 / 4 := by
  intro p P X
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  have hr256 : 0 < 256 := Nat.succ_pos 255
  have hlaw : ∀ i : Fin 256, ProbabilityTheory.HasLaw (X i) (scaledBinomial 1 p) P :=
    fun _ ↦ HasLaw.id
  have hDelta_eq : klDelta (1 / 4) p 1 = 7 := by
    rw [klDelta_def, hp_val, show (1 / ((1 / 4 : ℝ) / 2)) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      show (((1 : ℕ) : ℝ) + 1) = 2 by norm_num, show ((1 / 2 : ℝ) / (1 - 1 / 2)) = 1 by norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, Real.logb_one, max_self]; norm_num
  have hlog256 : Real.logb 2 (256 : ℕ) = 8 := by
    rw [show ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have hDelta_lt : klDelta (1 / 4) p 1 < Real.logb 2 (256 : ℕ) := by
    rw [hDelta_eq, hlog256]; norm_num
  have hno_sat : (Real.logb 2 (256 : ℕ) - klDelta (1 / 4) p 1) / (1 : ℕ) ≤ klBits 0 p := by
    rw [hlog256, hDelta_eq, klBits_zero_left, hp_val,
      show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
      Real.logb_inv, neg_neg, Real.logb_self_eq_one one_lt_two]; norm_num
  have hZ_eq : ∀ ω : ℝ, sampleMin X ω = ω := fun ω ↦
    le_antisymm ((sampleMin_le_iff hr256).mpr ⟨⟨0, hr256⟩, le_rfl⟩)
      ((le_sampleMin_iff hr256).mpr fun _ ↦ le_rfl)
  have hlt_prob : P.real {ω | sampleMin X ω < p} = 1 / 2 := by
    have hcongr : {ω : ℝ | sampleMin X ω < p} =ᵐ[P] ({0} : Set ℝ) := by
      filter_upwards [ae_range_of_hasLaw_scaledBinomial (HasLaw.id (μ := scaledBinomial 1 p))]
        with ω ⟨k, hk1, hω⟩
      change sampleMin X ω < p ↔ ω = 0
      rw [hZ_eq ω, hp_val, show ω = (k : ℝ) / (1 : ℕ) from hω, Nat.cast_one, div_one]
      interval_cases k <;> norm_num
    rw [measureReal_congr hcongr, scaledBinomial_real_zero (by decide) p, hp_val]; norm_num
  exact ⟨hlaw, hDelta_lt, hno_sat, min_dependent_ident_scaledBinomial_klBits_le (by decide)
    (by rw [hp_val]; norm_num) (by rw [hp_val]; norm_num) (by norm_num) (by norm_num) hlaw
    hDelta_lt, by linarith⟩

end Papers.arxiv_2502_18611
