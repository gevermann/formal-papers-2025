module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.Dilation
public import Papers.arxiv_2501_18026.WellPosedness

/-!
# Preservation of Positivity for Mild Solutions

Formalizes Section 4.3 of Hille, Lyons, and Muntean (`arXiv:2501.18026v1`):
- Inequality (4.31) (`negPart_mildSolution_le`) bounding the negative Jordan part $\mu_t^-$ of a
  mild solution via the scalar-dilated Duhamel representation;
- Proposition 4.6 (`nonneg_of_shiftedPositivity`) under the shifted-positivity condition (4.32);
- Pointwise negative-part estimates (4.35)–(4.36) (`negPart_specificReaction_add_smul_le`,
  `negPart_specificReaction_add_smul_le_of_nonneg`) for reaction maps $p_t(\mu) + F_t(\mu)\cdot\mu$;
- Proposition 4.7 (`nonneg_of_boundedRateAll`) under the global TV-ball bound (4.33);
- Theorem 4.8 (`nonneg_of_boundedRateNonneg`, `\label{thrm:positivity}`) under the positive-cone
  bound (4.37), via local $c$-dilated Picard iterations and closedness of $\mathcal{M}^+(\Omega)$.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

section Helpers

private lemma tvNorm_posPart_le {X : Type*} [MeasurableSpace X] (μ : FortetMourierMeasure X) :
    μ.posPart.tvNorm ≤ μ.tvNorm := by
  rw [FortetMourierMeasure.tvNorm_eq_apply_univ_of_nonneg μ.posPart_nonneg]
  conv_rhs => rw [FortetMourierMeasure.tvNorm_eq_posPart_add_negPart]
  exact le_add_of_nonneg_right
    (FortetMourierMeasure.nonneg_iff.mp μ.negPart_nonneg _ MeasurableSet.univ)

private lemma tvNorm_negPart_le {X : Type*} [MeasurableSpace X] (μ : FortetMourierMeasure X) :
    μ.negPart.tvNorm ≤ μ.tvNorm := by
  rw [FortetMourierMeasure.tvNorm_eq_apply_univ_of_nonneg μ.negPart_nonneg]
  conv_rhs => rw [FortetMourierMeasure.tvNorm_eq_posPart_add_negPart]
  exact le_add_of_nonneg_left
    (FortetMourierMeasure.nonneg_iff.mp μ.posPart_nonneg _ MeasurableSet.univ)

private lemma tvNorm_le_of_nonneg_le {X : Type*} [MeasurableSpace X]
    {μ ν : FortetMourierMeasure X} (hμ : 0 ≤ μ) (hμν : μ ≤ ν) :
    μ.tvNorm ≤ ν.tvNorm := by
  have hν : 0 ≤ ν := hμ.trans hμν
  rw [FortetMourierMeasure.tvNorm_eq_apply_univ_of_nonneg hμ,
    FortetMourierMeasure.tvNorm_eq_apply_univ_of_nonneg hν]
  exact FortetMourierMeasure.le_iff.mp hμν _ MeasurableSet.univ

private lemma le_of_sub_nonneg_fm {X : Type*} [MeasurableSpace X]
    {μ ν : FortetMourierMeasure X} (h : 0 ≤ ν - μ) : μ ≤ ν :=
  FortetMourierMeasure.le_iff.mpr fun s hs ↦
    sub_nonneg.mp ((FortetMourierMeasure.sub_apply ν μ s).symm ▸
      FortetMourierMeasure.nonneg_iff.mp h s hs)

private lemma smul_le_smul_of_nonneg_left_fm {X : Type*} [MeasurableSpace X]
    {c : ℝ} (hc : 0 ≤ c) {μ ν : FortetMourierMeasure X} (hμν : μ ≤ ν) :
    c • μ ≤ c • ν := by
  refine le_of_sub_nonneg_fm ?_
  rw [← smul_sub]
  exact FortetMourierMeasure.smul_nonneg hc (FortetMourierMeasure.nonneg_iff.mpr fun s hs ↦ by
    rw [FortetMourierMeasure.sub_apply, sub_nonneg]
    exact FortetMourierMeasure.le_iff.mp hμν s hs)

private lemma flowMarkov_mono {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {μ ν : FortetMourierMeasure (DomainType d k)} (hμν : μ ≤ ν) :
    flowMarkov v hv s t μ ≤ flowMarkov v hv s t ν := by
  refine le_of_sub_nonneg_fm ?_
  rw [← map_sub]
  exact flowMarkov_nonneg v hv s t (FortetMourierMeasure.nonneg_iff.mpr fun E hE ↦ by
    rw [FortetMourierMeasure.sub_apply, sub_nonneg]
    exact FortetMourierMeasure.le_iff.mp hμν E hE)

private lemma exists_gt_of_ofReal_lt {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tstar : ℝ≥0∞}
    (h : ENNReal.ofReal t₀ < Tstar) :
    ∃ T₁ : ℝ, t₀ < T₁ ∧ ENNReal.ofReal T₁ < Tstar := by
  rcases eq_or_ne Tstar ⊤ with rfl | htop
  · exact ⟨t₀ + 1, by linarith, ENNReal.ofReal_lt_top⟩
  · have ht₀_lt : t₀ < Tstar.toReal := by
      by_contra hle; push Not at hle
      exact (ENNReal.ofReal_le_ofReal hle).not_gt ((ENNReal.ofReal_toReal htop).symm ▸ h)
    have hT_pos : 0 < Tstar.toReal := ht₀.trans_lt ht₀_lt
    refine ⟨(t₀ + Tstar.toReal) / 2, by linarith, ?_⟩
    conv_rhs => rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr (by linarith)

/-- If `μ = A - B` in `FortetMourierMeasure X` with `0 ≤ A` and `0 ≤ B`, then `μ.negPart ≤ B`. -/
theorem negPart_le_of_eq_sub {X : Type*} [MeasurableSpace X]
    {μ A B : FortetMourierMeasure X} (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : μ = A - B) :
    μ.negPart ≤ B := by
  obtain ⟨S, hSm, hSp, hSn⟩ := μ.toSignedMeasure.toJordanDecomposition.mutuallySingular
  refine FortetMourierMeasure.le_iff.mpr fun E hE ↦ ?_
  have hEmS : MeasurableSet (E ∩ S) := hE.inter hSm
  have hEmSc : MeasurableSet (E ∩ Sᶜ) := hE.inter hSm.compl
  have hdisj : Disjoint (E ∩ S) (E ∩ Sᶜ) :=
    Disjoint.mono_left Set.inter_subset_right
      (Disjoint.mono_right Set.inter_subset_right disjoint_compl_right)
  have hneg_split : μ.negPart E = μ.negPart (E ∩ S) + μ.negPart (E ∩ Sᶜ) := by
    rw [FortetMourierMeasure.negPart_def, FortetMourierMeasure.ofMeasure_apply hE,
      FortetMourierMeasure.ofMeasure_apply hEmS, FortetMourierMeasure.ofMeasure_apply hEmSc,
      Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union hdisj hEmSc, Set.inter_union_compl E S]
  have hneg_Sc : μ.negPart (E ∩ Sᶜ) = 0 := by
    rw [FortetMourierMeasure.negPart_def, FortetMourierMeasure.ofMeasure_apply hEmSc,
      measureReal_eq_zero_iff]
    exact measure_mono_null Set.inter_subset_right hSn
  have hpos_S : μ.toSignedMeasure.toJordanDecomposition.posPart.real (E ∩ S) = 0 := by
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null Set.inter_subset_right hSp
  have hμ_ES : μ (E ∩ S) = -μ.negPart E := by
    rw [hneg_split, hneg_Sc, add_zero, FortetMourierMeasure.negPart_def,
      FortetMourierMeasure.ofMeasure_apply hEmS]
    conv_lhs =>
      change μ.toSignedMeasure (E ∩ S)
      rw [← μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition]
    change (μ.toSignedMeasure.toJordanDecomposition.posPart.toSignedMeasure -
      μ.toSignedMeasure.toJordanDecomposition.negPart.toSignedMeasure) (E ∩ S) = _
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hEmS,
      Measure.toSignedMeasure_apply_measurable hEmS, hpos_S, zero_sub]
  have hμ_sub : μ (E ∩ S) = A (E ∩ S) - B (E ∩ S) := by
    rw [hμ, FortetMourierMeasure.sub_apply]
  have hA_nn : 0 ≤ A (E ∩ S) := FortetMourierMeasure.nonneg_iff.mp hA _ hEmS
  have hB_mono : B (E ∩ S) ≤ B E := by
    have hB_split : B E = B (E ∩ S) + B (E ∩ Sᶜ) := by
      change B.toSignedMeasure E = B.toSignedMeasure (E ∩ S) + B.toSignedMeasure (E ∩ Sᶜ)
      conv_lhs => rw [← Set.inter_union_compl E S]
      exact VectorMeasure.of_union hdisj hEmS hEmSc
    have hB_Sc : 0 ≤ B (E ∩ Sᶜ) := FortetMourierMeasure.nonneg_iff.mp hB _ hEmSc
    linarith
  linarith

private lemma continuous_scalar_flowMarkov_pair {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (c t : ℝ) :
    Continuous fun p : ℝ × FortetMourierMeasure (DomainType d k) ↦
      Real.exp (-c * (t - p.1)) • flowMarkov v hv p.1 t p.2 := by
  have hflow : Continuous fun p : ℝ × FortetMourierMeasure (DomainType d k) ↦
      flowMarkov v hv p.1 t p.2 :=
    continuousOn_univ.mp (continuousOn_flowMarkov_comp hv
      continuous_fst.continuousOn continuousOn_const continuous_snd.continuousOn)
  have hexp : Continuous fun p : ℝ × FortetMourierMeasure (DomainType d k) ↦
      Real.exp (-c * (t - p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_fst))
  exact continuous_smul.comp (hexp.prodMk hflow)

private lemma aestronglyMeasurable_scalar_flowMarkov {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (c t₀ t : ℝ) {h : ℝ → FortetMourierMeasure (DomainType d k)}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioc t₀ t))) :
    AEStronglyMeasurable (fun s ↦ Real.exp (-c * (t - s)) • flowMarkov v hv s t (h s))
      (volume.restrict (Set.Ioc t₀ t)) := by
  have _ := separableSpace_fortetMourierMeasure (DomainType d k)
  have _ := UniformSpace.secondCountable_of_separable (FortetMourierMeasure (DomainType d k))
  exact ((continuous_scalar_flowMarkov_pair hv c t).measurable.comp_aemeasurable
    (aemeasurable_id.prodMk hh_meas.aemeasurable)).aestronglyMeasurable

private lemma scalarDilatedIntegrand_props {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (c t₀ t M : ℝ) {h : ℝ → FortetMourierMeasure (DomainType d k)}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioc t₀ t)))
    (hh_bdd : ∀ s ∈ Set.Ioc t₀ t, (h s).tvNorm ≤ M) :
    AEStronglyMeasurable
        (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ
          (Real.exp (-c * (t - s)) • flowMarkov v hv s t (h s)))
        (volume.restrict (Set.Ioc t₀ t)) ∧
      Integrable
        (fun s ↦ (Real.exp (-c * (t - s)) • flowMarkov v hv s t (h s)).tvNorm)
        (volume.restrict (Set.Ioc t₀ t)) := by
  have hsm := aestronglyMeasurable_toCompletion_of_aestronglyMeasurable
    (aestronglyMeasurable_scalar_flowMarkov hv c t₀ t hh_meas)
  refine ⟨hsm, ?_⟩
  rcases lt_or_ge t t₀ with htt₀ | ht₀t
  · rw [Set.Ioc_eq_empty (not_lt.mpr htt₀.le), Measure.restrict_empty]
    exact integrable_zero_measure
  let C_exp : ℝ := max (Real.exp (-c * (t - t₀))) 1
  have hC_exp : 0 ≤ C_exp := le_trans zero_le_one (le_max_right _ _)
  refine Integrable.of_bound (aestronglyMeasurable_tvNorm_of_aestronglyMeasurable_toCompletion hsm)
    (C_exp * max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (FortetMourierMeasure.tvNorm_nonneg _),
    FortetMourierMeasure.tvNorm_smul, abs_of_pos (Real.exp_pos _), tvNorm_flowMarkov_eq]
  have hexp_le : Real.exp (-c * (t - s)) ≤ C_exp := by
    rcases le_total c 0 with hc | hc
    · refine (Real.exp_le_exp.mpr ?_).trans (le_max_left _ _)
      nlinarith [hs.1]
    · refine (Real.exp_le_one_iff.mpr ?_).trans (le_max_right _ _)
      nlinarith [hs.2]
  exact mul_le_mul hexp_le ((hh_bdd s hs).trans (le_max_left M 0))
    (FortetMourierMeasure.tvNorm_nonneg _) hC_exp

private lemma integrable_gronwall_ae_nonneg {a b K M : ℝ} (_hab : a ≤ b) (hK : 0 ≤ K) (hM : 0 ≤ M)
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc a b)))
    (hu_nn : ∀ t ∈ Set.Icc a b, 0 ≤ u t) (hu_bdd : ∀ t ∈ Set.Icc a b, u t ≤ M)
    (hu_le : ∀ t ∈ Set.Icc a b, u t ≤ K * ∫ s in a..t, u s) :
    ∀ t ∈ Set.Icc a b, u t = 0 := by
  have hu_int_icc : IntegrableOn u (Set.Icc a b) volume :=
    Integrable.of_bound hu_meas M (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn t ht)]; exact hu_bdd t ht)
  have hu_int_sub : ∀ t ∈ Set.Icc a b, IntervalIntegrable u volume a t := fun t ht ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (hu_int_icc.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)))
  have hind : ∀ n : ℕ, ∀ t ∈ Set.Icc a b,
      u t ≤ M * ((K * (t - a)) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa using hu_bdd t ht
    | succ n ih =>
      intro t ht
      have hpoly_int : IntervalIntegrable
          (fun s ↦ M * ((K * (s - a)) ^ n / (n.factorial : ℝ))) volume a t :=
        ((continuous_const.mul (((continuous_const.mul (continuous_id.sub continuous_const)).pow n
          ).div_const _)).intervalIntegrable a t)
      have hint_mono : ∫ s in a..t, u s ≤
          ∫ s in a..t, M * ((K * (s - a)) ^ n / (n.factorial : ℝ)) :=
        intervalIntegral.integral_mono_on ht.1 (hu_int_sub t ht) hpoly_int fun s hs ↦
          ih s ⟨hs.1, hs.2.trans ht.2⟩
      have hint_eval : ∫ s in a..t, M * ((K * (s - a)) ^ n / (n.factorial : ℝ)) =
          M * (K ^ n * ((t - a) ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
        have heq : (fun s ↦ M * ((K * (s - a)) ^ n / (n.factorial : ℝ))) =
            fun s ↦ (M * K ^ n) * ((s - a) ^ n / (n.factorial : ℝ)) := by
          ext s; rw [mul_pow]; ring
        rw [heq, intervalIntegral.integral_const_mul]
        have hpow_int : ∫ s in a..t, (s - a) ^ n / (n.factorial : ℝ) =
            (t - a) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          have hF : ∀ s ∈ Set.uIcc a t, HasDerivAt
              (fun x : ℝ ↦ (x - a) ^ (n + 1) / ((n + 1).factorial : ℝ))
              ((s - a) ^ n / (n.factorial : ℝ)) s := fun s _ ↦ by
            have h1 : HasDerivAt (fun x : ℝ ↦ (x - a) ^ (n + 1))
                (((n + 1 : ℕ) : ℝ) * (s - a) ^ n * 1) s :=
              ((hasDerivAt_id' s).sub_const a).pow (n + 1)
            refine (h1.div_const _).congr_deriv ?_
            rw [Nat.factorial_succ]; push_cast
            rw [mul_one, mul_div_mul_left _ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
          simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hF
            ((((continuous_id.sub continuous_const).pow n).div_const _).intervalIntegrable a t)
        rw [hpow_int]; ring
      refine (hu_le t ht).trans ((mul_le_mul_of_nonneg_left (hint_mono.trans_eq hint_eval) hK
        ).trans_eq ?_)
      rw [Nat.factorial_succ, mul_pow]; push_cast; ring
  intro t ht
  refine le_antisymm ?_ (hu_nn t ht)
  have ht_le : K * (t - a) ≤ K * (b - a) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK
  have ht_nn : 0 ≤ K * (t - a) := mul_nonneg hK (sub_nonneg.mpr ht.1)
  have hlim : Tendsto (fun n : ℕ ↦ M * ((K * (b - a)) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.summable_pow_div_factorial (K * (b - a))).tendsto_atTop_zero.const_mul M
  refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hind n t ht).trans ?_)
  gcongr

end Helpers

/-! ## Section 1: Negative-Part Estimate (4.31) and Shifted Positivity (Proposition 4.6) -/

/-- **Inequality (4.31) (`eq:general estimate negative part`, `main.tex:737-739`)**: for any
mild solution `μ` to Problem (P) on `[t₀, T]` (`t₀ ≤ T`) with nonnegative initial datum `0 ≤ ν`
and any `c : ℝ`,
$$\mu_t^- \le \int_{t_0}^t e^{-c(t-s)} P^v_{s,t} [f_s(\mu_s) + c \mu_s]^-\,ds
  \qquad \text{for all } t \in [t_0, T].$$ -/
theorem negPart_mildSolution_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) (c : ℝ) {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {ν : FortetMourierMeasure (DomainType d k)} (hν : 0 ≤ ν)
    {μ : ℝ → FortetMourierMeasure (DomainType d k)} (hμ : IsMildSolutionOn v hv f t₀ T ν μ)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    (μ t).negPart ≤ measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
      (fun s ↦ Real.exp (-c * (t - s)) •
        flowMarkov v hv s t (f s.toNNReal (μ s) + c • μ s).negPart) := by
  obtain ⟨R, hR⟩ := hμ.2.2.1
  obtain ⟨C, _, hC⟩ := hf.2.2 (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
  let M : ℝ := C + |c| * max R 1
  let g : ℝ → FortetMourierMeasure (DomainType d k) := fun s ↦ f s.toNNReal (μ s) + c • μ s
  have hμ_sub : ContinuousOn μ (Set.Icc t₀ t) := hμ.1.mono (Set.Icc_subset_Icc_right ht.2)
  have hg_cont : ContinuousOn g (Set.Icc t₀ t) :=
    (hf.1.comp_continuousOn (continuous_real_toNNReal.continuousOn.prodMk hμ_sub)).add
      ((continuousOn_const (c := c)).smul hμ_sub)
  have hg_bdd : ∀ s ∈ Set.Ioc t₀ t, (g s).tvNorm ≤ M := fun s hs ↦ by
    have hsT : s ∈ Set.Icc t₀ T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hμs : (μ s).tvNorm ≤ max R 1 := (hR s hsT).trans (le_max_left R 1)
    refine (FortetMourierMeasure.tvNorm_add_le _ _).trans ?_
    rw [FortetMourierMeasure.tvNorm_smul]
    exact add_le_add (hC s.toNNReal (μ s) hμs)
      (mul_le_mul_of_nonneg_left hμs (abs_nonneg c))
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc t₀ t)) :=
    (hg_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  let gP : ℝ → FortetMourierMeasure (DomainType d k) := fun s ↦ (g s).posPart
  let gN : ℝ → FortetMourierMeasure (DomainType d k) := fun s ↦ (g s).negPart
  have hgP_props := scalarDilatedIntegrand_props hv c t₀ t M
    (aestronglyMeasurable_posPart_of_aestronglyMeasurable hg_meas)
    (fun s hs ↦ (tvNorm_posPart_le (g s)).trans (hg_bdd s hs))
  have hgN_props := scalarDilatedIntegrand_props hv c t₀ t M
    (aestronglyMeasurable_negPart_of_aestronglyMeasurable hg_meas)
    (fun s hs ↦ (tvNorm_negPart_le (g s)).trans (hg_bdd s hs))
  let IP : FortetMourierMeasure (DomainType d k) :=
    measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
      (fun s ↦ Real.exp (-c * (t - s)) • flowMarkov v hv s t (gP s))
  let IN : FortetMourierMeasure (DomainType d k) :=
    measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
      (fun s ↦ Real.exp (-c * (t - s)) • flowMarkov v hv s t (gN s))
  have hsplit_int : measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
      (fun s ↦ Real.exp (-c * (t - s)) • flowMarkov v hv s t (g s)) = IP - IN := by
    have hfn : (fun s ↦ Real.exp (-c * (t - s)) • flowMarkov v hv s t (g s)) =
        fun s ↦ Real.exp (-c * (t - s)) • flowMarkov v hv s t (gP s) -
          Real.exp (-c * (t - s)) • flowMarkov v hv s t (gN s) := by
      ext s
      rw [← smul_sub, ← map_sub, FortetMourierMeasure.posPart_sub_negPart]
    rw [hfn, measureBochnerIntegral_sub _ hgP_props.1 hgP_props.2 hgN_props.1 hgN_props.2]
  have hdil := isMildSolutionOn_scalar_dilated hv hf c ht₀T hμ t ht
  rw [show (fun s ↦ Real.exp (-c * (t - s)) •
      flowMarkov v hv s t (f s.toNNReal (μ s) + c • μ s)) =
      fun s ↦ Real.exp (-c * (t - s)) • flowMarkov v hv s t (g s) from rfl,
    hsplit_int, ← add_sub_assoc] at hdil
  have hhom_nn : 0 ≤ Real.exp (-c * (t - t₀)) • flowMarkov v hv t₀ t ν :=
    FortetMourierMeasure.smul_nonneg (Real.exp_pos _).le (flowMarkov_nonneg v hv t₀ t hν)
  have hIP_nn : 0 ≤ IP := measureBochnerIntegral_nonneg _ (Eventually.of_forall fun s ↦
    FortetMourierMeasure.smul_nonneg (Real.exp_pos _).le
      (flowMarkov_nonneg v hv s t (g s).posPart_nonneg))
  have hIN_nn : 0 ≤ IN := measureBochnerIntegral_nonneg _ (Eventually.of_forall fun s ↦
    FortetMourierMeasure.smul_nonneg (Real.exp_pos _).le
      (flowMarkov_nonneg v hv s t (g s).negPart_nonneg))
  exact negPart_le_of_eq_sub (FortetMourierMeasure.add_nonneg hhom_nn hIP_nn) hIN_nn hdil

/-- **Proposition 4.6 (`main.tex:742-748`)**: if `f` satisfies `(A1)`–`(A3)` and the
shifted-positivity condition (4.32) (`SatisfiesShiftedPositivity k f`), then every mild solution
`μ` on `[t₀, T*)` (`0 ≤ t₀`) with nonnegative initial condition `0 ≤ ν` satisfies `0 ≤ μ t` for
all `t ∈ [t₀, T*)`. -/
theorem nonneg_of_shiftedPositivity {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) (hshift : SatisfiesShiftedPositivity k f)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tstar : ℝ≥0∞}
    {ν : FortetMourierMeasure (DomainType d k)} (hν : 0 ≤ ν)
    {μ : ℝ → FortetMourierMeasure (DomainType d k)} (hμ : IsMildSolutionOnIco v hv f t₀ Tstar ν μ) :
    ∀ t : ℝ, t₀ ≤ t → ENNReal.ofReal t < Tstar → 0 ≤ μ t := by
  intro t ht₀t htT
  rcases eq_or_lt_of_le ht₀t with rfl | ht_gt
  · obtain ⟨T₁, hT₁_gt, hT₁_lt⟩ := exists_gt_of_ofReal_lt ht₀ hμ.1
    rw [(hμ.2 T₁ hT₁_gt hT₁_lt).2.1]
    exact hν
  · have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht_gt
    have hμ_on := hμ.2 t ht_gt htT
    obtain ⟨R₀, hR₀⟩ := hμ_on.2.2.1
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    obtain ⟨c, hc⟩ := hshift R t hR_pos ht_pos
    have hneg_le := negPart_mildSolution_le hv hf c ht_gt.le hν hμ_on
      (Set.right_mem_Icc.mpr ht_gt.le)
    have hcongr : measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun s ↦ Real.exp (-c * (t - s)) •
          flowMarkov v hv s t (f s.toNNReal (μ s) + c • μ s).negPart) = 0 := by
      rw [← measureBochnerIntegral_zero (volume.restrict (Set.Ioc t₀ t))]
      refine measureBochnerIntegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_nn : 0 ≤ s := ht₀.trans hs.1.le
      have hs_le : (s.toNNReal : ℝ) ≤ t := by
        rw [Real.coe_toNNReal s hs_nn]; exact hs.2
      have hμs_le : (μ s).tvNorm ≤ R :=
        (hR₀ s ⟨hs.1.le, hs.2⟩).trans (le_max_left R₀ 1)
      have hpos : 0 ≤ f s.toNNReal (μ s) + c • μ s := hc s.toNNReal hs_le (μ s) hμs_le
      rw [FortetMourierMeasure.negPart_eq_zero_iff.mpr hpos, map_zero, smul_zero]
    rw [hcongr] at hneg_le
    have hneg0 : (μ t).negPart = 0 :=
      le_antisymm hneg_le (μ t).negPart_nonneg
    exact FortetMourierMeasure.negPart_eq_zero_iff.mp hneg0

/-! ## Section 2: Specific Reaction Negative-Part Bounds and Proposition 4.7 -/

private lemma withDensityBounded_sub_fun {X : Type*} [MeasurableSpace X]
    {g₁ g₂ : X → ℝ} (hg₁_meas : Measurable g₁) (hg₁_bdd : ∃ C, ∀ x, |g₁ x| ≤ C)
    (hg₂_meas : Measurable g₂) (hg₂_bdd : ∃ C, ∀ x, |g₂ x| ≤ C)
    (hdiff_meas : Measurable (fun x ↦ g₁ x - g₂ x))
    (hdiff_bdd : ∃ C, ∀ x, |g₁ x - g₂ x| ≤ C) (μ : FortetMourierMeasure X) :
    μ.withDensityBounded (fun x ↦ g₁ x - g₂ x) hdiff_meas hdiff_bdd =
      μ.withDensityBounded g₁ hg₁_meas hg₁_bdd - μ.withDensityBounded g₂ hg₂_meas hg₂_bdd := by
  refine FortetMourierMeasure.ext_of_forall_measurableSet fun s hs ↦ ?_
  rw [FortetMourierMeasure.sub_apply,
    FortetMourierMeasure.withDensityBounded_apply _ _ _ _ hs,
    FortetMourierMeasure.withDensityBounded_apply _ _ _ _ hs,
    FortetMourierMeasure.withDensityBounded_apply _ _ _ _ hs]
  obtain ⟨C₁, hC₁⟩ := hg₁_bdd
  obtain ⟨C₂, hC₂⟩ := hg₂_bdd
  have hp1 : IntegrableOn g₁ s μ.toSignedMeasure.toJordanDecomposition.posPart :=
    (Integrable.of_bound hg₁_meas.aestronglyMeasurable C₁
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC₁ x)).integrableOn
  have hp2 : IntegrableOn g₂ s μ.toSignedMeasure.toJordanDecomposition.posPart :=
    (Integrable.of_bound hg₂_meas.aestronglyMeasurable C₂
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC₂ x)).integrableOn
  have hn1 : IntegrableOn g₁ s μ.toSignedMeasure.toJordanDecomposition.negPart :=
    (Integrable.of_bound hg₁_meas.aestronglyMeasurable C₁
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC₁ x)).integrableOn
  have hn2 : IntegrableOn g₂ s μ.toSignedMeasure.toJordanDecomposition.negPart :=
    (Integrable.of_bound hg₂_meas.aestronglyMeasurable C₂
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC₂ x)).integrableOn
  rw [integral_sub hp1 hp2, integral_sub hn1 hn2]
  ring

private lemma withDensityBounded_le_smul_of_nonneg {X : Type*} [MeasurableSpace X]
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C)
    {M : ℝ} (hM : ∀ x, g x ≤ M) {μ : FortetMourierMeasure X} (hμ : 0 ≤ μ) :
    μ.withDensityBounded g hg_meas hg_bdd ≤ M • μ := by
  refine FortetMourierMeasure.le_iff.mpr fun s hs ↦ ?_
  rw [FortetMourierMeasure.withDensityBounded_apply _ _ _ _ hs,
    FortetMourierMeasure.negPart_eq_zero_of_nonneg hμ,
    Measure.restrict_zero, integral_zero_measure, sub_zero,
    FortetMourierMeasure.smul_apply]
  obtain ⟨C, hC⟩ := hg_bdd
  have hg_int : IntegrableOn g s μ.toSignedMeasure.toJordanDecomposition.posPart :=
    (Integrable.of_bound hg_meas.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)).integrableOn
  have hmono := setIntegral_mono_on hg_int (integrableOn_const (measure_ne_top _ _)) hs
    fun x _ ↦ hM x
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
  refine hmono.trans_eq ?_
  congr 1
  have hpos := FortetMourierMeasure.posPart_eq_self_of_nonneg hμ
  conv_rhs => rw [← hpos, FortetMourierMeasure.posPart_def,
    FortetMourierMeasure.ofMeasure_apply hs]

/-- **Inequality (4.35) (`eq:estimate neg part`, `main.tex:767-770`)**: for `0 ≤ p`, bounded
measurable `g : X → ℝ`, and any `μ : FortetMourierMeasure X`,
$$[p + g \cdot \mu]^- \le g^- \cdot \mu^+ + g^+ \cdot \mu^-.$$ -/
theorem negPart_specificReaction_add_smul_le {X : Type*} [MeasurableSpace X]
    {p : FortetMourierMeasure X} (hp : 0 ≤ p) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C)
    (hgP_meas : Measurable (fun x ↦ max (g x) 0))
    (hgP_bdd : ∃ C, ∀ x, |max (g x) 0| ≤ C)
    (hgN_meas : Measurable (fun x ↦ max (-g x) 0))
    (hgN_bdd : ∃ C, ∀ x, |max (-g x) 0| ≤ C)
    (μ : FortetMourierMeasure X) :
    (p + μ.withDensityBounded g hg_meas hg_bdd).negPart ≤
      μ.posPart.withDensityBounded (fun x ↦ max (-g x) 0) hgN_meas hgN_bdd +
        μ.negPart.withDensityBounded (fun x ↦ max (g x) 0) hgP_meas hgP_bdd := by
  have hg_eq : g = fun x ↦ max (g x) 0 - max (-g x) 0 := by
    ext x
    rcases le_total 0 (g x) with hx | hx
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  obtain ⟨C_g, hCg⟩ := hg_bdd
  have hpm_bdd : ∃ C, ∀ x, |max (g x) 0 - max (-g x) 0| ≤ C := ⟨C_g, fun x ↦ by
    have hx : max (g x) 0 - max (-g x) 0 = g x := (congrFun hg_eq x).symm
    rw [hx]; exact hCg x⟩
  have h_split : p + μ.withDensityBounded g hg_meas ⟨C_g, hCg⟩ =
      (p + μ.posPart.withDensityBounded (fun x ↦ max (g x) 0) hgP_meas hgP_bdd +
        μ.negPart.withDensityBounded (fun x ↦ max (-g x) 0) hgN_meas hgN_bdd) -
      (μ.posPart.withDensityBounded (fun x ↦ max (-g x) 0) hgN_meas hgN_bdd +
        μ.negPart.withDensityBounded (fun x ↦ max (g x) 0) hgP_meas hgP_bdd) := by
    conv_lhs =>
      rw [← FortetMourierMeasure.posPart_sub_negPart μ, sub_eq_add_neg,
        FortetMourierMeasure.withDensityBounded_add g hg_meas ⟨C_g, hCg⟩,
        ← neg_one_smul ℝ μ.negPart,
        FortetMourierMeasure.withDensityBounded_smul g hg_meas ⟨C_g, hCg⟩ (-1), neg_one_smul]
    have h1 : μ.posPart.withDensityBounded g hg_meas ⟨C_g, hCg⟩ =
        μ.posPart.withDensityBounded (fun x ↦ max (g x) 0) hgP_meas hgP_bdd -
          μ.posPart.withDensityBounded (fun x ↦ max (-g x) 0) hgN_meas hgN_bdd := by
      have hcongr : μ.posPart.withDensityBounded g hg_meas ⟨C_g, hCg⟩ =
          μ.posPart.withDensityBounded (fun x ↦ max (g x) 0 - max (-g x) 0)
            (hgP_meas.sub hgN_meas) hpm_bdd :=
        FortetMourierMeasure.ext_of_forall_measurableSet fun s hs ↦ by
          simp only [FortetMourierMeasure.withDensityBounded_apply _ _ _ _ hs, ← hg_eq]
      rw [hcongr, withDensityBounded_sub_fun hgP_meas hgP_bdd hgN_meas hgN_bdd]
    have h2 : μ.negPart.withDensityBounded g hg_meas ⟨C_g, hCg⟩ =
        μ.negPart.withDensityBounded (fun x ↦ max (g x) 0) hgP_meas hgP_bdd -
          μ.negPart.withDensityBounded (fun x ↦ max (-g x) 0) hgN_meas hgN_bdd := by
      have hcongr : μ.negPart.withDensityBounded g hg_meas ⟨C_g, hCg⟩ =
          μ.negPart.withDensityBounded (fun x ↦ max (g x) 0 - max (-g x) 0)
            (hgP_meas.sub hgN_meas) hpm_bdd :=
        FortetMourierMeasure.ext_of_forall_measurableSet fun s hs ↦ by
          simp only [FortetMourierMeasure.withDensityBounded_apply _ _ _ _ hs, ← hg_eq]
      rw [hcongr, withDensityBounded_sub_fun hgP_meas hgP_bdd hgN_meas hgN_bdd]
    rw [h1, h2]; abel
  refine negPart_le_of_eq_sub ?_ ?_ h_split
  · exact FortetMourierMeasure.add_nonneg
      (FortetMourierMeasure.add_nonneg hp (FortetMourierMeasure.withDensityBounded_nonneg
        hgP_meas hgP_bdd (fun _ ↦ le_max_right _ _) μ.posPart_nonneg))
      (FortetMourierMeasure.withDensityBounded_nonneg
        hgN_meas hgN_bdd (fun _ ↦ le_max_right _ _) μ.negPart_nonneg)
  · exact FortetMourierMeasure.add_nonneg
      (FortetMourierMeasure.withDensityBounded_nonneg
        hgN_meas hgN_bdd (fun _ ↦ le_max_right _ _) μ.posPart_nonneg)
      (FortetMourierMeasure.withDensityBounded_nonneg
        hgP_meas hgP_bdd (fun _ ↦ le_max_right _ _) μ.negPart_nonneg)

/-- **Inequality (4.36) (`main.tex:771-774`)**: when `0 ≤ p` and `0 ≤ g x ≤ M` for all `x`,
`[p + g · μ]^- ≤ M • μ^-`. -/
theorem negPart_specificReaction_add_smul_le_of_nonneg {X : Type*} [MeasurableSpace X]
    {p : FortetMourierMeasure X} (hp : 0 ≤ p) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C)
    (hg0 : ∀ x, 0 ≤ g x) {M : ℝ} (hgM : ∀ x, g x ≤ M) (μ : FortetMourierMeasure X) :
    (p + μ.withDensityBounded g hg_meas hg_bdd).negPart ≤ M • μ.negPart := by
  have h_split : p + μ.withDensityBounded g hg_meas hg_bdd =
      (p + μ.posPart.withDensityBounded g hg_meas hg_bdd) -
        μ.negPart.withDensityBounded g hg_meas hg_bdd := by
    conv_lhs =>
      rw [← FortetMourierMeasure.posPart_sub_negPart μ, sub_eq_add_neg,
        FortetMourierMeasure.withDensityBounded_add g hg_meas hg_bdd,
        ← neg_one_smul ℝ μ.negPart,
        FortetMourierMeasure.withDensityBounded_smul g hg_meas hg_bdd (-1), neg_one_smul]
    abel
  have h1 : (p + μ.withDensityBounded g hg_meas hg_bdd).negPart ≤
      μ.negPart.withDensityBounded g hg_meas hg_bdd :=
    negPart_le_of_eq_sub
      (FortetMourierMeasure.add_nonneg hp
        (FortetMourierMeasure.withDensityBounded_nonneg hg_meas hg_bdd hg0 μ.posPart_nonneg))
      (FortetMourierMeasure.withDensityBounded_nonneg hg_meas hg_bdd hg0 μ.negPart_nonneg)
      h_split
  exact h1.trans (withDensityBounded_le_smul_of_nonneg hg_meas hg_bdd hgM μ.negPart_nonneg)

private lemma specificReaction_add_smul_eq_withDensity {d : ℕ} {k : DomainKind}
    (p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ)
    (s : ℝ≥0) (μ : FortetMourierMeasure (DomainType d k)) (c : ℝ)
    (hg_meas : Measurable (fun x ↦ F s μ x + c))
    (hg_bdd : ∃ K, ∀ x, |F s μ x + c| ≤ K) :
    specificReaction p F s μ + c • μ =
      p s μ + μ.withDensityBounded (fun x ↦ F s μ x + c) hg_meas hg_bdd := by
  rw [specificReaction_apply, add_assoc]
  congr 1
  refine FortetMourierMeasure.ext_of_forall_measurableSet fun E hE ↦ ?_
  rw [FortetMourierMeasure.add_apply, FortetMourierMeasure.smul_apply,
    FortetMourierMeasure.withDensityBoundedCLM_apply,
    FortetMourierMeasure.withDensityBounded_apply _ _ _ _ hE,
    FortetMourierMeasure.withDensityBounded_apply _ _ _ _ hE]
  have hCF : ∀ x, |F s μ x| ≤ ‖F s μ‖ := fun x ↦ (F s μ).norm_apply_le x
  have hp_int : IntegrableOn (F s μ) E μ.toSignedMeasure.toJordanDecomposition.posPart :=
    (Integrable.of_bound (F s μ).continuous.measurable.aestronglyMeasurable ‖F s μ‖
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hCF x)).integrableOn
  have hn_int : IntegrableOn (F s μ) E μ.toSignedMeasure.toJordanDecomposition.negPart :=
    (Integrable.of_bound (F s μ).continuous.measurable.aestronglyMeasurable ‖F s μ‖
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hCF x)).integrableOn
  rw [integral_add hp_int (integrableOn_const (measure_ne_top _ _)),
    integral_add hn_int (integrableOn_const (measure_ne_top _ _)),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have hμE : μ E =
      μ.toSignedMeasure.toJordanDecomposition.posPart.real E -
        μ.toSignedMeasure.toJordanDecomposition.negPart.real E := by
    conv_lhs =>
      change μ.toSignedMeasure E
      rw [← μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition]
    change (μ.toSignedMeasure.toJordanDecomposition.posPart.toSignedMeasure -
      μ.toSignedMeasure.toJordanDecomposition.negPart.toSignedMeasure) E = _
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE]
  rw [hμE]; ring

/-- **Proposition 4.7 (`prop:positivity mild solution semilinear`, `main.tex:756-763`)**:
if `f_t(μ) = p_t(μ) + F_t(μ) · μ` satisfies `(A1)`–`(A3)` with `0 ≤ p_t(μ)` and `F` satisfies the
global TV-ball sup-norm bound (4.33) (`SatisfiesBoundedRateAll k F`), then any mild solution `μ`
with nonnegative initial datum `0 ≤ ν` satisfies `0 ≤ μ t` for all `t ∈ [t₀, T*)`. -/
theorem nonneg_of_boundedRateAll {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hf : IsAdmissibleReaction (specificReaction p F)) (hp_nonneg : ∀ t μ, 0 ≤ p t μ)
    (hF_bdd : SatisfiesBoundedRateAll k F) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tstar : ℝ≥0∞}
    {ν : FortetMourierMeasure (DomainType d k)} (hν : 0 ≤ ν)
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOnIco v hv (specificReaction p F) t₀ Tstar ν μ) :
    ∀ t : ℝ, t₀ ≤ t → ENNReal.ofReal t < Tstar → 0 ≤ μ t := by
  intro t ht₀t htT
  rcases eq_or_lt_of_le ht₀t with rfl | ht_gt
  · obtain ⟨T₁, hT₁_gt, hT₁_lt⟩ := exists_gt_of_ofReal_lt ht₀ hμ.1
    rw [(hμ.2 T₁ hT₁_gt hT₁_lt).2.1]
    exact hν
  · have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht_gt
    have hμ_on := hμ.2 t ht_gt htT
    obtain ⟨R₀, hR₀⟩ := hμ_on.2.2.1
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    obtain ⟨C, hC_pos, hC⟩ := hF_bdd R t hR_pos ht_pos
    let c : ℝ := C
    have hc_nn : 0 ≤ c := hC_pos.le
    let u : ℝ → ℝ := fun s ↦ (μ s).negPart.tvNorm
    have hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc t₀ t)) :=
      aestronglyMeasurable_tvNorm_of_aestronglyMeasurable_toCompletion
        (aestronglyMeasurable_toCompletion_of_aestronglyMeasurable
          (aestronglyMeasurable_negPart_of_aestronglyMeasurable
            (hμ_on.1.aestronglyMeasurable measurableSet_Icc)))
    have hu_nn : ∀ s ∈ Set.Icc t₀ t, 0 ≤ u s := fun s _ ↦ (μ s).negPart.tvNorm_nonneg
    have hu_bdd : ∀ s ∈ Set.Icc t₀ t, u s ≤ R := fun s hs ↦
      (tvNorm_negPart_le (μ s)).trans ((hR₀ s hs).trans (le_max_left R₀ 1))
    obtain ⟨C₃, _, hC₃⟩ := hf.2.2 R hR_pos
    have hu_le : ∀ t' ∈ Set.Icc t₀ t, u t' ≤ (2 * c) * ∫ s in t₀..t', u s := by
      intro t' ht'
      have hneg_le := negPart_mildSolution_le hv hf c ht_gt.le hν hμ_on ht'
      have hpt_le : ∀ s ∈ Set.Ioc t₀ t',
          (specificReaction p F s.toNNReal (μ s) + c • μ s).negPart ≤ (2 * c) • (μ s).negPart := by
        intro s hs
        have hs_nn : 0 ≤ s := ht₀.trans hs.1.le
        have hs_le : (s.toNNReal : ℝ) ≤ t := by
          rw [Real.coe_toNNReal s hs_nn]; exact hs.2.trans ht'.2
        have hμs_le : (μ s).tvNorm ≤ R :=
          (hR₀ s ⟨hs.1.le, hs.2.trans ht'.2⟩).trans (le_max_left R₀ 1)
        have hFs := hC s.toNNReal hs_le (μ s) hμs_le
        let g : DomainType d k → ℝ := fun x ↦ F s.toNNReal (μ s) x + c
        have hg_meas : Measurable g := (F s.toNNReal (μ s)).continuous.measurable.add_const c
        have hg_bdd : ∃ K, ∀ x, |g x| ≤ K := ⟨C + c, fun x ↦ by
          have habs : |F s.toNNReal (μ s) x| ≤ C := by
            simpa [Real.norm_eq_abs] using
              ((F s.toNNReal (μ s)).toBoundedContinuousFunction.norm_coe_le_norm x).trans hFs
          exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hc_nn]; linarith)⟩
        have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by
          have habs : |F s.toNNReal (μ s) x| ≤ C := by
            simpa [Real.norm_eq_abs] using
              ((F s.toNNReal (μ s)).toBoundedContinuousFunction.norm_coe_le_norm x).trans hFs
          linarith [neg_le_of_abs_le habs]
        have hg2c : ∀ x, g x ≤ 2 * c := fun x ↦ by
          have habs : |F s.toNNReal (μ s) x| ≤ C := by
            simpa [Real.norm_eq_abs] using
              ((F s.toNNReal (μ s)).toBoundedContinuousFunction.norm_coe_le_norm x).trans hFs
          linarith [le_of_abs_le habs]
        rw [specificReaction_add_smul_eq_withDensity p F s.toNNReal (μ s) c hg_meas hg_bdd]
        exact negPart_specificReaction_add_smul_le_of_nonneg
          (hp_nonneg s.toNNReal (μ s)) hg_meas hg_bdd hg0 hg2c (μ s)
      let gN : ℝ → FortetMourierMeasure (DomainType d k) :=
        fun s ↦ (specificReaction p F s.toNNReal (μ s) + c • μ s).negPart
      let hN : ℝ → FortetMourierMeasure (DomainType d k) :=
        fun s ↦ (2 * c) • (μ s).negPart
      have hle_ae :
          (fun s ↦ Real.exp (-c * (t' - s)) • flowMarkov v hv s t' (gN s)) ≤ᵐ[
            volume.restrict (Set.Ioc t₀ t')]
          (fun s ↦ Real.exp (-c * (t' - s)) • flowMarkov v hv s t' (hN s)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact smul_le_smul_of_nonneg_left_fm (Real.exp_pos _).le
          (flowMarkov_mono v hv s t' (hpt_le s hs))
      have hμ_sub' : ContinuousOn μ (Set.Icc t₀ t') := hμ_on.1.mono (Set.Icc_subset_Icc_right ht'.2)
      have hg_cont : ContinuousOn (fun s ↦ specificReaction p F s.toNNReal (μ s) + c • μ s)
          (Set.Icc t₀ t') :=
        (hf.1.comp_continuousOn (continuous_real_toNNReal.continuousOn.prodMk hμ_sub')).add
          ((continuousOn_const (c := c)).smul hμ_sub')
      have hgN_meas : AEStronglyMeasurable gN (volume.restrict (Set.Ioc t₀ t')) :=
        aestronglyMeasurable_negPart_of_aestronglyMeasurable
          ((hg_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
      have hhN_meas : AEStronglyMeasurable hN (volume.restrict (Set.Ioc t₀ t')) :=
        (aestronglyMeasurable_negPart_of_aestronglyMeasurable
          ((hμ_sub'.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))).const_smul (2 * c)
      have hgN_bdd : ∀ s ∈ Set.Ioc t₀ t', (gN s).tvNorm ≤ C₃ + c * R := fun s hs ↦ by
        have hμs : (μ s).tvNorm ≤ R :=
          (hR₀ s ⟨hs.1.le, hs.2.trans ht'.2⟩).trans (le_max_left R₀ 1)
        refine (tvNorm_negPart_le _).trans ((FortetMourierMeasure.tvNorm_add_le _ _).trans ?_)
        rw [FortetMourierMeasure.tvNorm_smul, abs_of_nonneg hc_nn]
        exact add_le_add (hC₃ s.toNNReal (μ s) hμs) (mul_le_mul_of_nonneg_left hμs hc_nn)
      have hhN_bdd : ∀ s ∈ Set.Ioc t₀ t', (hN s).tvNorm ≤ (2 * c) * R := fun s hs ↦ by
        have hμs : (μ s).tvNorm ≤ R :=
          (hR₀ s ⟨hs.1.le, hs.2.trans ht'.2⟩).trans (le_max_left R₀ 1)
        dsimp only [hN]
        rw [FortetMourierMeasure.tvNorm_smul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((tvNorm_negPart_le _).trans hμs) (by positivity)
      have hp1 := scalarDilatedIntegrand_props hv c t₀ t' (C₃ + c * R) hgN_meas hgN_bdd
      have hp2 := scalarDilatedIntegrand_props hv c t₀ t' ((2 * c) * R) hhN_meas hhN_bdd
      have hint_mono := measureBochnerIntegral_mono (volume.restrict (Set.Ioc t₀ t'))
        hp1.1 hp1.2 hp2.1 hp2.2 hle_ae
      have hcomb := hneg_le.trans hint_mono
      have htv := tvNorm_le_of_nonneg_le (μ t').negPart_nonneg hcomb
      refine htv.trans ((tvNorm_measureBochnerIntegral_le _ _).trans ?_)
      have hu_int_t' : Integrable (fun s ↦ (2 * c) * u s) (volume.restrict (Set.Ioc t₀ t')) := by
        have hu_sub : IntegrableOn u (Set.Ioc t₀ t') volume :=
          Integrable.of_bound
            (hu_meas.mono_measure (Measure.restrict_mono
              (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht'.2)) le_rfl))
            R (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn s ⟨hs.1.le, hs.2.trans ht'.2⟩)]
              exact hu_bdd s ⟨hs.1.le, hs.2.trans ht'.2⟩)
        exact hu_sub.const_mul (2 * c)
      refine (setIntegral_mono_on hp2.2 hu_int_t' measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_
      · dsimp only [hN, u]
        have h2c : 0 ≤ 2 * c := mul_nonneg zero_le_two hc_nn
        rw [FortetMourierMeasure.tvNorm_smul, abs_of_pos (Real.exp_pos _), tvNorm_flowMarkov_eq,
          FortetMourierMeasure.tvNorm_smul, abs_of_nonneg h2c]
        have hexp1 : Real.exp (-c * (t' - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
        calc Real.exp (-c * (t' - s)) * (2 * c * (μ s).negPart.tvNorm)
            ≤ 1 * (2 * c * (μ s).negPart.tvNorm) :=
              mul_le_mul_of_nonneg_right hexp1 (mul_nonneg h2c (μ s).negPart.tvNorm_nonneg)
          _ = 2 * c * (μ s).negPart.tvNorm := one_mul _
      · rw [integral_const_mul, intervalIntegral.integral_of_le ht'.1]
    have hu_zero := integrable_gronwall_ae_nonneg ht_gt.le (mul_nonneg zero_le_two hc_nn) hR_pos.le
      hu_meas hu_nn hu_bdd hu_le t (Set.right_mem_Icc.mpr ht_gt.le)
    have hnorm0 : ‖(μ t).negPart‖ = 0 :=
      le_antisymm ((FortetMourierMeasure.norm_le_tvNorm _).trans_eq hu_zero) (norm_nonneg _)
    exact FortetMourierMeasure.negPart_eq_zero_iff.mp (norm_eq_zero.mp hnorm0)

/-- **Proposition 4.7 (`prop:positivity mild solution semilinear`, `main.tex:756-763`)**
stated directly with the Proposition 2.4 admissibility hypotheses on `p` and `F`. -/
theorem nonneg_of_boundedRateAll_of_admissible {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hp : IsAdmissibleReaction p) (hp_nonneg : ∀ t μ, 0 ≤ p t μ)
    (hF_cont : Continuous (Function.uncurry F)) (hF2 : SatisfiesA2Prime F)
    (hF3 : SatisfiesA3Prime F) (hF_bdd : SatisfiesBoundedRateAll k F)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tstar : ℝ≥0∞}
    {ν : FortetMourierMeasure (DomainType d k)} (hν : 0 ≤ ν)
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOnIco v hv (specificReaction p F) t₀ Tstar ν μ) :
    ∀ t : ℝ, t₀ ≤ t → ENNReal.ofReal t < Tstar → 0 ≤ μ t :=
  nonneg_of_boundedRateAll hv (isAdmissibleReaction_specificReaction hp hF_cont hF2 hF3)
    hp_nonneg hF_bdd ht₀ hν hμ

/-! ## Section 3: Local Dilated Picard Iteration and Theorem 4.8 (`thrm:positivity`) -/

/-- Local $c$-dilated Picard contraction and positivity on a subinterval `[t', t' + τ']`:
given `t' ≥ 0` with `ENNReal.ofReal t' < Tstar` and `0 ≤ μ t'`, there exist `τ' > 0`, `c > 0`,
`r' > (μ t').tvNorm`, and a sequence of iterates `μ_iter : ℕ →
(Set.Icc t' (t' + τ') →ᵇ FortetMourierMeasure (DomainType d k))` such that:
- `ENNReal.ofReal (t' + τ') < Tstar`;
- `μ_iter 0 t = Real.exp (-c * (t.1 - t')) • flowMarkov v hv t' t.1 (μ t')`;
- `μ_iter (n + 1)` is the `(c • id)`-dilated Picard iterate of `μ_iter n`;
- for every `n` and `t`, `0 ≤ μ_iter n t` and `(μ_iter n t).tvNorm ≤ r'`;
- for every `t`, `μ_iter n t → μ t.1` in `FortetMourierMeasure (DomainType d k)` as `n → ∞`. -/
theorem exists_dilatedPicard_contractive_nonneg {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hf : IsAdmissibleReaction (specificReaction p F)) (hp_nonneg : ∀ t μ, 0 ≤ p t μ)
    (hF_bdd : SatisfiesBoundedRateNonneg k F) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tstar : ℝ≥0∞}
    {ν : FortetMourierMeasure (DomainType d k)}
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOnIco v hv (specificReaction p F) t₀ Tstar ν μ)
    {t' : ℝ} (ht'₁ : t₀ ≤ t') (ht'₂ : ENNReal.ofReal t' < Tstar) (hμt' : 0 ≤ μ t') :
    ∃ (τ' c r' : ℝ) (hτ' : 0 < τ')
      (μ_iter : ℕ → Set.Icc t' (t' + τ') →ᵇ FortetMourierMeasure (DomainType d k)),
      0 < c ∧
      (μ t').tvNorm < r' ∧
      ENNReal.ofReal (t' + τ') < Tstar ∧
      (∀ t : Set.Icc t' (t' + τ'),
        μ_iter 0 t = Real.exp (-c * (t.1 - t')) • flowMarkov v hv t' t.1 (μ t')) ∧
      (∀ n : ℕ, μ_iter (n + 1) = dilatedPicardOp v hv (specificReaction p F) hf
        (c • ContinuousLinearMap.id ℝ (FortetMourierMeasure (DomainType d k)))
        t' τ' hτ'.le (μ_iter n)) ∧
      (∀ n : ℕ, ∀ t : Set.Icc t' (t' + τ'), 0 ≤ μ_iter n t ∧ (μ_iter n t).tvNorm ≤ r') ∧
      (∀ s : ℝ≥0, (s : ℝ) ≤ t' + τ' →
        ∀ ρ : FortetMourierMeasure (DomainType d k), 0 ≤ ρ → ρ.tvNorm ≤ r' →
          0 ≤ specificReaction p F s ρ + c • ρ) ∧
      (∀ t : Set.Icc t' (t' + τ'), Tendsto (fun n ↦ μ_iter n t) atTop (𝓝 (μ t.1))) := by
  obtain ⟨τ₁, hτ₁, hT₁_lt, _⟩ :=
    exists_picardIterate_of_isMildSolutionOnIco hv hf ht₀ hμ ht'₁ ht'₂ zero_lt_one
  have hmild₁ : IsMildSolutionOn v hv (specificReaction p F) t' (t' + τ₁) (μ t') μ :=
    mildSolutionOn_restrict hv hf ht'₁ (by linarith) le_rfl (hμ.2 (t' + τ₁) (by linarith) hT₁_lt)
  obtain ⟨R₀, hR₀⟩ := hmild₁.2.2.1
  let δ₁ : ℝ := max R₀ ((μ t').tvNorm) + 1
  have hδ₁ : 0 < δ₁ := add_pos_of_nonneg_of_pos
    (le_trans (μ t').tvNorm_nonneg (le_max_right R₀ _)) zero_lt_one
  have hmild₁_ball : ∀ t ∈ Set.Icc t' (t' + τ₁), (μ t).tvNorm ≤ (μ t').tvNorm + δ₁ :=
    fun t ht ↦ (hR₀ t ht).trans (by dsimp [δ₁]; linarith [le_max_left R₀ (μ t').tvNorm,
      (μ t').tvNorm_nonneg])
  let r' : ℝ := (μ t').tvNorm + δ₁ + 1
  have hr' : (μ t').tvNorm + δ₁ < r' := by dsimp [r']; linarith
  have hr'_pos : 0 < r' := by dsimp [r']; linarith [(μ t').tvNorm_nonneg, hδ₁]
  have hT₁_pos : 0 < t' + τ₁ := by linarith [ht₀.trans ht'₁]
  obtain ⟨c, hc_pos, hc_bdd⟩ := hF_bdd r' (t' + τ₁) hr'_pos hT₁_pos
  let B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k) :=
    c • ContinuousLinearMap.id ℝ (FortetMourierMeasure (DomainType d k))
  have hB_neg :
      (-B) = (-c) • ContinuousLinearMap.id ℝ (FortetMourierMeasure (DomainType d k)) := by
    ext1 m; simp [B]
  have hcomm : ∀ s t : ℝ, t' ≤ s → s ≤ t → t ≤ t' + τ₁ →
      (flowMarkov v hv s t).comp B = B.comp (flowMarkov v hv s t) := fun _ _ _ _ _ ↦ by
    ext1 m; simp [B]
  obtain ⟨N, _, hN_pos, _, hpart⟩ := dilatedPicardOp_contractive_partition hv hf B
    le_rfl hτ₁ le_rfl hcomm hδ₁ hmild₁ hmild₁_ball hr'
  let τ' : ℝ := τ₁ / (N : ℝ)
  have hτ'_pos : 0 < τ' := div_pos hτ₁ (Nat.cast_pos.mpr hN_pos)
  have hτ'_le_τ₁ : τ' ≤ τ₁ := div_le_self hτ₁.le (by exact_mod_cast hN_pos)
  obtain ⟨hδ₀_pos, hmap, hcontr, μ₀, hμ₀_mem, hμ₀_fix, hμ₀_uniq, hμ₀_agree, hμ₀_end⟩ :=
    hpart 0 hN_pos
  revert hδ₀_pos hmap hcontr μ₀ hμ₀_mem hμ₀_fix hμ₀_uniq hμ₀_agree hμ₀_end
  rw [show t' + ((0 : ℕ) : ℝ) * (τ₁ / (N : ℝ)) = t' by simp]
  intro hδ₀_pos hmap hcontr μ₀ _ _ hμ₀_uniq hμ₀_agree _
  have hT'_lt : ENNReal.ofReal (t' + τ') < Tstar :=
    (ENNReal.ofReal_le_ofReal (add_le_add_right hτ'_le_τ₁ t')).trans_lt hT₁_lt
  have hx₀_cont : ContinuousOn
      (fun t : ℝ ↦ Real.exp (-c * (t - t')) • flowMarkov v hv t' t (μ t'))
      (Set.Icc t' (t' + τ')) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.smul
      ((continuous_flowMarkov_apply hv t').comp
        (continuous_id.prodMk continuous_const)).continuousOn
  let x₀ : Set.Icc t' (t' + τ') →ᵇ FortetMourierMeasure (DomainType d k) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨Set.Icc t' (t' + τ') |>.domRestrict
        (fun t : ℝ ↦ Real.exp (-c * (t - t')) • flowMarkov v hv t' t (μ t')),
      hx₀_cont.domRestrict⟩
  have hx₀_apply : ∀ t : Set.Icc t' (t' + τ'),
      x₀ t = Real.exp (-c * (t.1 - t')) • flowMarkov v hv t' t.1 (μ t') := fun _ ↦ rfl
  have hx₀_init : x₀ ⟨t', Set.left_mem_Icc.mpr (le_add_of_nonneg_right hτ'_pos.le)⟩ = μ t' := by
    rw [hx₀_apply]; simp
  have hx₀_mem : x₀ ∈ picardBall t' τ' hτ'_pos.le (μ t') (r' - (μ t').tvNorm) := by
    refine ⟨hx₀_init, fun t ↦ ?_⟩
    rw [hx₀_apply, FortetMourierMeasure.tvNorm_smul, abs_of_pos (Real.exp_pos _),
      tvNorm_flowMarkov_eq]
    have hexp1 : Real.exp (-c * (t.1 - t')) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.2.1, hc_pos])
    calc Real.exp (-c * (t.1 - t')) * (μ t').tvNorm
        ≤ 1 * (μ t').tvNorm :=
          mul_le_mul_of_nonneg_right hexp1 (μ t').tvNorm_nonneg
      _ = (μ t').tvNorm := one_mul _
      _ ≤ (μ t').tvNorm + (r' - (μ t').tvNorm) := le_add_of_nonneg_right hδ₀_pos.le
  let T_op := dilatedPicardOp v hv (specificReaction p F) hf B t' τ' hτ'_pos.le
  let μ_iter : ℕ → Set.Icc t' (t' + τ') →ᵇ FortetMourierMeasure (DomainType d k) :=
    fun n ↦ T_op^[n] x₀
  have hreac_nn : ∀ s : ℝ≥0, (s : ℝ) ≤ t' + τ' →
      ∀ ρ : FortetMourierMeasure (DomainType d k), 0 ≤ ρ → ρ.tvNorm ≤ r' →
        0 ≤ specificReaction p F s ρ + c • ρ := by
    intro s hs ρ hρ_nn hρ_tv
    have hs₁ : (s : ℝ) ≤ t' + τ₁ := hs.trans (add_le_add_right hτ'_le_τ₁ t')
    have hFs := hc_bdd s hs₁ ρ hρ_nn hρ_tv
    let g : DomainType d k → ℝ := fun x ↦ F s ρ x + c
    have hg_meas : Measurable g := (F s ρ).continuous.measurable.add_const c
    have hg_bdd : ∃ K, ∀ x, |g x| ≤ K := ⟨c + c, fun x ↦ by
      have habs : |F s ρ x| ≤ c := by
        simpa [Real.norm_eq_abs] using
          ((F s ρ).toBoundedContinuousFunction.norm_coe_le_norm x).trans hFs
      exact (abs_add_le _ _).trans (by rw [abs_of_pos hc_pos]; linarith)⟩
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by
      have habs : |F s ρ x| ≤ c := by
        simpa [Real.norm_eq_abs] using
          ((F s ρ).toBoundedContinuousFunction.norm_coe_le_norm x).trans hFs
      linarith [neg_le_of_abs_le habs]
    rw [specificReaction_add_smul_eq_withDensity p F s ρ c hg_meas hg_bdd]
    exact FortetMourierMeasure.add_nonneg (hp_nonneg s ρ)
      (FortetMourierMeasure.withDensityBounded_nonneg hg_meas hg_bdd hg0 hρ_nn)
  have hiter_props : ∀ n : ℕ, μ_iter n ∈ picardBall t' τ' hτ'_pos.le (μ t') (r' - (μ t').tvNorm) ∧
      ∀ t : Set.Icc t' (t' + τ'), 0 ≤ μ_iter n t ∧ (μ_iter n t).tvNorm ≤ r' := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx₀_mem, fun t ↦ ⟨?_, ?_⟩⟩
      · dsimp only [μ_iter]; rw [Function.iterate_zero, id_eq, hx₀_apply]
        exact FortetMourierMeasure.smul_nonneg (Real.exp_pos _).le
          (flowMarkov_nonneg v hv t' t.1 hμt')
      · dsimp only [μ_iter]; rw [Function.iterate_zero, id_eq]
        simpa only [add_sub_cancel] using hx₀_mem.2 t
    | succ n ih =>
      have hmem : μ_iter (n + 1) ∈ picardBall t' τ' hτ'_pos.le (μ t') (r' - (μ t').tvNorm) := by
        dsimp only [μ_iter]; rw [Function.iterate_succ_apply']
        exact hmap ih.1
      refine ⟨hmem, fun t ↦ ⟨?_, ?_⟩⟩
      · dsimp only [μ_iter]; rw [Function.iterate_succ_apply']
        rw [dilatedPicardOp_apply_of_mem_picardBall hv hf B hτ'_pos.le ih.1 t,
          dilatedPicardKernel_def, hB_neg, FortetMourierMeasure.opExp_smul_id]
        have hhom_nn : 0 ≤ Real.exp ((t.1 - t') * -c) • flowMarkov v hv t' t.1 (μ t') :=
          FortetMourierMeasure.smul_nonneg (Real.exp_pos _).le
            (flowMarkov_nonneg v hv t' t.1 hμt')
        have hint_nn : 0 ≤ measureBochnerIntegral (volume.restrict (Set.Ioc t' t.1))
            (fun s ↦ FortetMourierMeasure.opExp
              ((-c) • ContinuousLinearMap.id ℝ (FortetMourierMeasure (DomainType d k))) (t.1 - s)
              (flowMarkov v hv s t.1
                (specificReaction p F s.toNNReal (μ_iter n (Set.projIcc t' (t' + τ')
                  (le_add_of_nonneg_right hτ'_pos.le) s)) +
                  B (μ_iter n (Set.projIcc t' (t' + τ')
                    (le_add_of_nonneg_right hτ'_pos.le) s))))) := by
          refine measureBochnerIntegral_nonneg _ ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs_mem : s ∈ Set.Icc t' (t' + τ') := ⟨hs.1.le, hs.2.trans t.2.2⟩
          have hs_nn : 0 ≤ s := ht₀.trans (ht'₁.trans hs.1.le)
          have hs_le : (s.toNNReal : ℝ) ≤ t' + τ' := by
            rw [Real.coe_toNNReal s hs_nn]; exact hs_mem.2
          let s_icc : Set.Icc t' (t' + τ') :=
            Set.projIcc t' (t' + τ') (le_add_of_nonneg_right hτ'_pos.le) s
          have hσ_nn : 0 ≤ specificReaction p F s.toNNReal (μ_iter n s_icc) + B (μ_iter n s_icc) :=
            hreac_nn s.toNNReal hs_le (μ_iter n s_icc) (ih.2 s_icc).1 (ih.2 s_icc).2
          rw [FortetMourierMeasure.opExp_smul_id]
          exact FortetMourierMeasure.smul_nonneg (Real.exp_pos _).le
            (flowMarkov_nonneg v hv s t.1 hσ_nn)
        exact FortetMourierMeasure.add_nonneg hhom_nn hint_nn
      · simpa only [add_sub_cancel] using hmem.2 t
  have hsc := isComplete_picardBall t' τ' hτ'_pos.le (μ t') (r' - (μ t').tvNorm)
  have htend_bcf : Tendsto μ_iter atTop
      (𝓝 (hcontr.efixedPoint' T_op hsc hmap x₀ hx₀_mem (edist_ne_top _ _))) :=
    hcontr.tendsto_iterate_efixedPoint' hsc hmap hx₀_mem (edist_ne_top _ _)
  have hefp_eq : hcontr.efixedPoint' T_op hsc hmap x₀ hx₀_mem (edist_ne_top _ _) = μ₀ :=
    hμ₀_uniq _ (hcontr.efixedPoint_mem' hsc hmap hx₀_mem (edist_ne_top _ _))
      (hcontr.efixedPoint_isFixedPt' hsc hmap hx₀_mem (edist_ne_top _ _))
  rw [hefp_eq] at htend_bcf
  have htend_pt : ∀ t : Set.Icc t' (t' + τ'), Tendsto (fun n ↦ μ_iter n t) atTop (𝓝 (μ t.1)) := by
    intro t
    have heval := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp htend_bcf).tendsto_at t
    simpa only [hμ₀_agree t] using heval
  exact ⟨τ', c, r', hτ'_pos, μ_iter, hc_pos, by dsimp [r']; linarith, hT'_lt, hx₀_apply,
    fun n ↦ Function.iterate_succ_apply' T_op n x₀, fun n ↦ (hiter_props n).2, hreac_nn,
    htend_pt⟩

/-- **Theorem 4.8 (`thrm:positivity`, `main.tex:794-801`)**: if `f_t(μ) = p_t(μ) + F_t(μ) · μ`
satisfies `(A1)`–`(A3)` with `0 ≤ p_t(μ)` and `F` satisfies the positive-cone sup-norm bound
(4.37) (`SatisfiesBoundedRateNonneg k F`), then any mild solution `μ` with nonnegative initial
datum `0 ≤ ν` satisfies `0 ≤ μ t` for all `t ∈ [t₀, T*)`. -/
theorem nonneg_of_boundedRateNonneg {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hf : IsAdmissibleReaction (specificReaction p F)) (hp_nonneg : ∀ t μ, 0 ≤ p t μ)
    (hF_bdd : SatisfiesBoundedRateNonneg k F) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tstar : ℝ≥0∞}
    {ν : FortetMourierMeasure (DomainType d k)} (hν : 0 ≤ ν)
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOnIco v hv (specificReaction p F) t₀ Tstar ν μ) :
    ∀ t : ℝ, t₀ ≤ t → ENNReal.ofReal t < Tstar → 0 ≤ μ t := by
  let S : Set ℝ := {T : ℝ | t₀ ≤ T ∧ ENNReal.ofReal T < Tstar ∧
    ∀ s : ℝ, t₀ ≤ s → s ≤ T → 0 ≤ μ s}
  have ht₀_mem : t₀ ∈ S := ⟨le_rfl, hμ.1, fun s h1 h2 ↦ by
    obtain rfl : s = t₀ := le_antisymm h2 h1
    obtain ⟨T₁, hT₁_gt, hT₁_lt⟩ := exists_gt_of_ofReal_lt ht₀ hμ.1
    rw [(hμ.2 T₁ hT₁_gt hT₁_lt).2.1]
    exact hν⟩
  let Tpos : ℝ≥0∞ := ⨆ T ∈ S, ENNReal.ofReal T
  have hTpos_gt_t₀ : ENNReal.ofReal t₀ < Tpos := by
    obtain ⟨τ', _, _, hτ', _, _, _, hT'_lt, _, _, hiter, _, htend⟩ :=
      exists_dilatedPicard_contractive_nonneg hv hf hp_nonneg hF_bdd ht₀ hμ le_rfl hμ.1
        (ht₀_mem.2.2 t₀ le_rfl le_rfl)
    have hmem : t₀ + τ' ∈ S := by
      refine ⟨by linarith, hT'_lt, fun s hs₁ hs₂ ↦ ?_⟩
      exact FortetMourierMeasure.isClosed_nonneg.mem_of_tendsto
        (htend ⟨s, hs₁, hs₂⟩) (Eventually.of_forall fun n ↦ (hiter n ⟨s, hs₁, hs₂⟩).1)
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le
      (le_iSup₂ (f := fun T (_ : T ∈ S) ↦ ENNReal.ofReal T) (t₀ + τ') hmem)
  have hTpos_le : Tpos ≤ Tstar := iSup₂_le fun _ hT ↦ hT.2.1.le
  have h_lt_Tpos : ∀ t : ℝ, t₀ ≤ t → ENNReal.ofReal t < Tpos → 0 ≤ μ t := by
    intro t ht₀t ht_lt
    rcases lt_iSup_iff.mp ht_lt with ⟨T', hlt'⟩
    rcases lt_iSup_iff.mp hlt' with ⟨hT', hlt'⟩
    have ht_le : t ≤ T' := by
      by_contra hnot; push Not at hnot
      exact (ENNReal.ofReal_le_ofReal hnot.le).not_gt hlt'
    exact hT'.2.2 t ht₀t ht_le
  have hTpos_eq : Tpos = Tstar := by
    by_contra hne
    have hlt : Tpos < Tstar := lt_of_le_of_ne hTpos_le hne
    have htop : Tpos ≠ ⊤ := hlt.ne_top
    let t' : ℝ := Tpos.toReal
    have ht'_ofReal : ENNReal.ofReal t' = Tpos := ENNReal.ofReal_toReal htop
    have ht'₁ : t₀ < t' := by
      by_contra hle; push Not at hle
      exact (ENNReal.ofReal_le_ofReal hle).not_gt (ht'_ofReal.symm ▸ hTpos_gt_t₀)
    have ht'₂ : ENNReal.ofReal t' < Tstar := ht'_ofReal.symm ▸ hlt
    have hμ_cont : ContinuousAt μ t' := by
      obtain ⟨T₁, hT₁_gt, hT₁_lt⟩ := exists_gt_of_ofReal_lt (ht₀.trans ht'₁.le) ht'₂
      have hmild₁ := hμ.2 T₁ (ht'₁.trans hT₁_gt) hT₁_lt
      exact hmild₁.1.continuousAt (Icc_mem_nhds ht'₁ hT₁_gt)
    have hμt'_nn : 0 ≤ μ t' := by
      have hseq : Tendsto (fun n : ℕ ↦ max t₀ (t' - 1 / ((n : ℝ) + 1))) atTop (𝓝 t') := by
        have hsub : Tendsto (fun n : ℕ ↦ t' - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t' - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [max_eq_right ht'₁.le] using (tendsto_const_nhds (x := t₀)).max hsub
      refine FortetMourierMeasure.isClosed_nonneg.mem_of_tendsto (hμ_cont.tendsto.comp hseq)
        (Eventually.of_forall fun n ↦ h_lt_Tpos _ (le_max_left _ _) ?_)
      have hlt_real : max t₀ (t' - 1 / ((n : ℝ) + 1)) < t' :=
        max_lt ht'₁ (sub_lt_self t' Nat.one_div_pos_of_nat)
      have ht'_pos : 0 < t' := ht₀.trans_lt ht'₁
      rw [← ht'_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff ht'_pos).mpr hlt_real
    obtain ⟨τ', _, _, hτ', _, _, _, hT'_lt, _, _, hiter, _, htend⟩ :=
      exists_dilatedPicard_contractive_nonneg hv hf hp_nonneg hF_bdd ht₀ hμ ht'₁.le ht'₂ hμt'_nn
    have hmem_ext : t' + τ' ∈ S := by
      refine ⟨by linarith, hT'_lt, fun s hs₁ hs₂ ↦ ?_⟩
      rcases le_or_gt s t' with hst' | ht's
      · rcases eq_or_lt_of_le hst' with rfl | hlt_s
        · exact hμt'_nn
        · exact h_lt_Tpos s hs₁ (ht'_ofReal ▸ (ENNReal.ofReal_lt_ofReal_iff (ht₀.trans_lt ht'₁)).mpr
            hlt_s)
      · exact FortetMourierMeasure.isClosed_nonneg.mem_of_tendsto
          (htend ⟨s, ht's.le, hs₂⟩) (Eventually.of_forall fun n ↦ (hiter n ⟨s, ht's.le, hs₂⟩).1)
    have hle_Tpos : ENNReal.ofReal (t' + τ') ≤ Tpos :=
      le_iSup₂ (f := fun T (_ : T ∈ S) ↦ ENNReal.ofReal T) (t' + τ') hmem_ext
    have hgt_Tpos : Tpos < ENNReal.ofReal (t' + τ') := by
      rw [← ht'_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact hgt_Tpos.not_ge hle_Tpos
  intro t ht₀t htT
  exact h_lt_Tpos t ht₀t (hTpos_eq ▸ htT)

/-- **Theorem 4.8 (`thrm:positivity`, `main.tex:794-801`)** stated directly with the
Proposition 2.4 admissibility hypotheses on `p` and `F`. -/
theorem nonneg_of_boundedRateNonneg_of_admissible {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ}
    (hp : IsAdmissibleReaction p) (hp_nonneg : ∀ t μ, 0 ≤ p t μ)
    (hF_cont : Continuous (Function.uncurry F)) (hF2 : SatisfiesA2Prime F)
    (hF3 : SatisfiesA3Prime F) (hF_bdd : SatisfiesBoundedRateNonneg k F)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tstar : ℝ≥0∞}
    {ν : FortetMourierMeasure (DomainType d k)} (hν : 0 ≤ ν)
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOnIco v hv (specificReaction p F) t₀ Tstar ν μ) :
    ∀ t : ℝ, t₀ ≤ t → ENNReal.ofReal t < Tstar → 0 ≤ μ t :=
  nonneg_of_boundedRateNonneg hv (isAdmissibleReaction_specificReaction hp hF_cont hF2 hF3)
    hp_nonneg hF_bdd ht₀ hν hμ

end Papers.arxiv_2501_18026

end
