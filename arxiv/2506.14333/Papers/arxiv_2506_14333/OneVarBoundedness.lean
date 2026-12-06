module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Boundedness of
   Hausdorff-type operators with two-variable kernels on Lebesgue spaces", arXiv:2506.14333v1,
   https://arxiv.org/abs/2506.14333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14333.Boundedness

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bounded-Kernel and One-Variable Kernel Corollaries

Formalization of Corollaries 2.5 and 2.6 (Section 2) from A. R. Mirotin, *Boundedness of
Hausdorff-type operators with two-variable kernels on Lebesgue spaces* (`arXiv:2506.14333v1`),
without requiring `[SigmaFinite μ]`, together with nontrivial `volume` witnesses on `ℝ`.

## Main declarations

* `Papers.arxiv_2506_14333.ae_integrable_hausdorffOp_of_bound`,
  `Papers.arxiv_2506_14333.eLpNorm_hausdorffOp_le_of_bound`,
  `Papers.arxiv_2506_14333.memLp_hausdorffOp_of_bound`,
  `Papers.arxiv_2506_14333.hausdorffOpCLMOfBound`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffOpCLMOfBound`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffOpCLMOfBound_of_ae_eq`,
  `Papers.arxiv_2506_14333.norm_hausdorffOpCLMOfBound_le` (and the `p = ∞` companions
  `Papers.arxiv_2506_14333.ae_integrable_hausdorffOp_of_bound_top`,
  `Papers.arxiv_2506_14333.eLpNorm_hausdorffOp_le_of_bound_top`,
  `Papers.arxiv_2506_14333.memLp_hausdorffOp_of_bound_top`,
  `Papers.arxiv_2506_14333.hausdorffOpCLMOfBoundTop`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffOpCLMOfBoundTop`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffOpCLMOfBoundTop_of_ae_eq`,
  `Papers.arxiv_2506_14333.norm_hausdorffOpCLMOfBoundTop_le`): `L^p(ν') → L^p(ν)` boundedness for
  kernels dominated `μ`-a.e. by a scalar function `φ : Ω → ℝ`, without requiring `[SigmaFinite μ]`.
* `Papers.arxiv_2506_14333.ae_integrable_hausdorffOneVarOp`,
  `Papers.arxiv_2506_14333.eLpNorm_hausdorffOneVarOp_le`,
  `Papers.arxiv_2506_14333.memLp_hausdorffOneVarOp`,
  `Papers.arxiv_2506_14333.hausdorffOneVarOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffOneVarOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffOneVarOpCLM_of_ae_eq`,
  `Papers.arxiv_2506_14333.norm_hausdorffOneVarOpCLM_le`: specialization to one-variable kernels
  `Φ : Ω → ℂ` for all `1 ≤ p ≤ ∞` without `[SigmaFinite μ]`.
* `Papers.arxiv_2506_14333.hausdorffOneVarOpCLMIndicatorTwoMul`,
  `Papers.arxiv_2506_14333.hausdorffOneVarOpCLMIndicatorTwoMul_ne_zero`,
  `Papers.arxiv_2506_14333.hausdorffOpCLMIndicatorTwoMul`,
  `Papers.arxiv_2506_14333.hausdorffOpCLMIndicatorTwoMul_ne_zero`: concrete nontrivial
  witnesses on `(ℝ, volume)` for `A u x = 2 * x`.

## Source correspondence

* Section 2, Corollary 2.5 (Corollary 5, `Bdd_Lq_Lp_arXiv.tex:252-258`, and the `p = ∞` companion
  norm): `hausdorffOpCLMOfBound` and `hausdorffOpCLMOfBoundTop` with their slice-integrability,
  function-level, and norm bounds.
* Section 2, Corollary 2.6 (Corollary 6, `Bdd_Lq_Lp_arXiv.tex:262-264`): `hausdorffOneVarOpCLM`
  with its slice-integrability, function-level, and norm bounds.
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory
open scoped ENNReal NNReal

section BoundedKernelCorollary

variable {Ω S S' : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S']
  {Φ : Ω → S → ℂ} {A : Ω → S → S'} {μ : Measure Ω} {ν : Measure S} {ν' : Measure S'}
  {m : Ω → ℝ} {φ : Ω → ℝ}

private lemma sigmaFinite_restrict_support_of_lintegral_lt_top {w : Ω → ℝ≥0∞}
    (hw : Measurable w) (hw_int : ∫⁻ u, w u ∂μ < ⊤) :
    SigmaFinite (μ.restrict {u | w u ≠ 0}) := by
  let s : Set Ω := {u | w u ≠ 0}
  have hs : MeasurableSet s := (hw (measurableSet_singleton 0)).compl
  let B : ℕ → Set Ω := fun n ↦ sᶜ ∪ {u | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ w u}
  refine ⟨⟨⟨B, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hsub : B n ∩ s ⊆ {u | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ w u} := by
      intro u hu
      rcases hu.1 with hnc | hge
      · exact absurd hu.2 hnc
      · exact hge
    have hc_pos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    have hmarkov : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * μ {u | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ w u} ≤
        ∫⁻ u, w u ∂μ :=
      mul_meas_ge_le_lintegral hw _
    have hfin : μ {u | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ w u} < ⊤ := by
      by_contra htop
      have htop' : μ {u | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ w u} = ⊤ :=
        top_le_iff.mp (not_lt.mp htop)
      rw [htop', ENNReal.mul_top hc_pos.ne'] at hmarkov
      exact not_lt_of_ge hmarkov hw_int
    rw [Measure.restrict_apply' hs]
    exact (measure_mono hsub).trans_lt hfin
  · ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B]
    by_cases hu : u ∈ s
    · obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (show w u ≠ 0 from hu)
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
      refine ⟨k - 1, Or.inr ?_⟩
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      rw [hk1]
      exact hk.le
    · exact ⟨0, Or.inl hu⟩

private lemma sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top
    {p : ℝ≥0∞} (hagree : AgreesWeaklyWith A μ ν ν' m) (hφ : Measurable φ)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m p < ⊤) :
    SigmaFinite (μ.restrict {u | φ u ≠ 0}) := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · let w : Ω → ℝ≥0∞ := fun u ↦ ‖(φ u : ℂ)‖ₑ
    have hw : Measurable w := (Complex.continuous_ofReal.measurable.comp hφ).eNorm
    have hw_int : ∫⁻ u, w u ∂μ < ⊤ := by
      simpa only [hausdorffOneVarNorm_top] using hφ_fin
    have hset : {u | w u ≠ 0} = {u | φ u ≠ 0} := by
      ext u
      simp [w]
    rw [← hset]
    exact sigmaFinite_restrict_support_of_lintegral_lt_top hw hw_int
  · let w : Ω → ℝ≥0∞ := fun u ↦ ‖(φ u : ℂ)‖ₑ * ENNReal.ofReal (m u ^ (-(1 / p.toReal)))
    have hw : Measurable w :=
      (Complex.continuous_ofReal.measurable.comp hφ).eNorm.mul
        (ENNReal.measurable_ofReal.comp (hagree.measurable.pow_const _))
    have hw_int : ∫⁻ u, w u ∂μ < ⊤ := by
      simpa only [hausdorffOneVarNorm_of_ne_top _ _ _ hptop] using hφ_fin
    have hset : {u | w u ≠ 0} = {u | φ u ≠ 0} := by
      ext u
      have hm_ne : ENNReal.ofReal (m u ^ (-(1 / p.toReal))) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hagree.pos u) _)).ne'
      simp only [Set.mem_ofPred_eq, w, ne_eq, mul_eq_zero, hm_ne, or_false, eNorm_eq_zero,
        Complex.ofReal_eq_zero]
    rw [← hset]
    exact sigmaFinite_restrict_support_of_lintegral_lt_top hw hw_int

private lemma agreesWeaklyWith_restrict (hagree : AgreesWeaklyWith A μ ν ν' m) (s : Set Ω) :
    AgreesWeaklyWith A (μ.restrict s) ν ν' m :=
  (agreesWeaklyWith_iff A (μ.restrict s) ν ν' m).mpr
    ((agreesWeaklyWith_iff A μ ν ν' m).mp hagree)

omit [MeasurableSpace S] [MeasurableSpace S'] in
private lemma ae_compl_ne_zero_mul_eq_zero (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (f : S' → ℂ) (x : S) :
    ∀ᵐ u ∂μ, u ∉ {u | φ u ≠ 0} → Φ u x * f (A u x) = 0 := by
  filter_upwards [hbound] with u hu hnot
  simp only [ne_eq, not_not] at hnot
  have hle : ‖Φ u x‖ ≤ 0 := hnot ▸ hu x
  have hzero : Φ u x = 0 := norm_le_zero_iff.mp hle
  simp [hzero]

omit [MeasurableSpace S] [MeasurableSpace S'] in
private lemma hausdorffOp_eq_restrict_ne_zero (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (f : S' → ℂ) :
    hausdorffOp Φ A μ f = hausdorffOp Φ A (μ.restrict {u | φ u ≠ 0}) f := by
  ext x
  simp only [hausdorffOp_apply, smul_eq_mul]
  exact (setIntegral_eq_integral_of_ae_compl_eq_zero (ae_compl_ne_zero_mul_eq_zero hbound f x)).symm

private lemma hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm
    (Φ : Ω → S → ℂ) (μ : Measure Ω) (ν : Measure S) (m : Ω → ℝ) (φ : Ω → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) (hΦ : Measurable (Function.uncurry Φ))
    (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u) (s : Set Ω) :
    hausdorffMixedNorm Φ (μ.restrict s) ν m p p ≤
      hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m p := by
  have hΦ_sec : ∀ᵐ u ∂μ.restrict s, AEStronglyMeasurable (Φ u) ν :=
    .of_forall fun u ↦ (hΦ.comp measurable_prodMk_left).aestronglyMeasurable
  have hbd : ∀ᵐ u ∂μ.restrict s, ∀ x, ‖Φ u x‖ ≤ ‖(φ u : ℂ)‖ := by
    filter_upwards [ae_mono Measure.restrict_le_self hbound] with u hu x
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hu x).trans (le_abs_self (φ u))
  refine (hausdorffMixedNorm_le_hausdorffOneVarNorm Φ (fun u ↦ (φ u : ℂ)) (μ.restrict s) ν m
    hp hptop hΦ_sec hbd).trans ?_
  rw [hausdorffOneVarNorm_of_ne_top _ _ _ hptop, hausdorffOneVarNorm_of_ne_top _ _ _ hptop]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

private lemma hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm_top
    (Φ : Ω → S → ℂ) (μ : Measure Ω) (ν : Measure S) (m : Ω → ℝ) (φ : Ω → ℝ)
    (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u) (s : Set Ω) :
    hausdorffMixedNorm Φ (μ.restrict s) ν m ∞ ∞ ≤
      hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m ∞ := by
  rw [hausdorffMixedNorm_top_top, hausdorffOneVarNorm_top]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
  rw [eNorm_eq_self]
  calc
    ∫⁻ u, ‖Φ u x‖ₑ ∂(μ.restrict s)
        ≤ ∫⁻ u, ‖(φ u : ℂ)‖ₑ ∂(μ.restrict s) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mono Measure.restrict_le_self hbound] with u hu
          rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
            coe_nnNorm, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
          exact (hu x).trans (le_abs_self (φ u))
    _ ≤ ∫⁻ u, ‖(φ u : ℂ)‖ₑ ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- `μ`-a.e. slice integrability for `hausdorffOp` under a scalar kernel bound `‖Φ u x‖ ≤ φ u`
for `1 ≤ p < ∞`, without assuming `[SigmaFinite μ]`. -/
theorem ae_integrable_hausdorffOp_of_bound [SigmaFinite ν] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hφ : Measurable φ) (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m p < ⊤) {f : S' → ℂ}
    (hf : MemLp f p ν') :
    ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u x * f (A u x)) μ := by
  have hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  have hmix_lt : hausdorffMixedNorm Φ (μ.restrict {u | φ u ≠ 0}) ν m p p < ⊤ :=
    (hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm Φ μ ν m φ hp hptop hΦ hbound
      _).trans_lt hφ_fin
  have hint_res := ae_integrable_hausdorffOp hp le_rfl hΦ hA_meas
    (agreesWeaklyWith_restrict hagree _) hmix_lt hf
  filter_upwards [hint_res] with x hx
  exact IntegrableOn.integrable_of_ae_notMem_eq_zero hx
    (ae_compl_ne_zero_mul_eq_zero hbound f x)

/-- `L^p(ν') → L^p(ν)` seminorm bound for `hausdorffOp` under a scalar kernel bound
`‖Φ u x‖ ≤ φ u` for `1 ≤ p < ∞`, without assuming `[SigmaFinite μ]`. -/
theorem eLpNorm_hausdorffOp_le_of_bound [SigmaFinite ν] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hφ : Measurable φ) (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m p < ⊤) {f : S' → ℂ}
    (hf : MemLp f p ν') :
    eLpNorm (hausdorffOp Φ A μ f) p ν ≤
      hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m p * eLpNorm f p ν' := by
  have hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  have hmix_le := hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm Φ μ ν m φ hp hptop hΦ hbound
    {u | φ u ≠ 0}
  rw [hausdorffOp_eq_restrict_ne_zero hbound f]
  exact (eLpNorm_hausdorffOp_le hp le_rfl hΦ hA_meas (agreesWeaklyWith_restrict hagree _)
    (hmix_le.trans_lt hφ_fin) hf).trans (by gcongr)

/-- `MemLp` preservation for `hausdorffOp` under a scalar kernel bound `‖Φ u x‖ ≤ φ u` for
`1 ≤ p < ∞`, without assuming `[SigmaFinite μ]`. -/
theorem memLp_hausdorffOp_of_bound [SigmaFinite ν] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hφ : Measurable φ) (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m p < ⊤) {f : S' → ℂ}
    (hf : MemLp f p ν') :
    MemLp (hausdorffOp Φ A μ f) p ν :=
  (eLpNorm_hausdorffOp_le_of_bound hp hptop hΦ hA_meas hagree hφ hbound hφ_fin hf).trans_lt
    (ENNReal.mul_lt_top hφ_fin hf.eLpNorm_lt_top)

/-- Bundled bounded `ℂ`-linear operator `Lp ℂ p ν' →L[ℂ] Lp ℂ p ν` for a kernel dominated `μ`-a.e.
by `φ : Ω → ℝ` with `1 ≤ p < ∞`, without assuming `[SigmaFinite μ]`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffOpCLMOfBound [SigmaFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hptop : p ≠ ∞) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hφ : Measurable φ) (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m p < ⊤) :
    Lp ℂ p ν' →L[ℂ] Lp ℂ p ν :=
  let _hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  hausdorffOpCLM le_rfl hΦ hA_meas (agreesWeaklyWith_restrict hagree {u | φ u ≠ 0})
    ((hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm Φ μ ν m φ Fact.out hptop hΦ hbound
      {u | φ u ≠ 0}).trans_lt hφ_fin)

/-- Almost-everywhere representative of `hausdorffOpCLMOfBound`. -/
theorem coeFn_hausdorffOpCLMOfBound [SigmaFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hptop : p ≠ ∞) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hφ : Measurable φ) (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m p < ⊤) (f : Lp ℂ p ν') :
    hausdorffOpCLMOfBound hptop hΦ hA_meas hagree hφ hbound hφ_fin f =ᵐ[ν]
      hausdorffOp Φ A μ f := by
  have hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  rw [hausdorffOp_eq_restrict_ne_zero hbound f]
  exact coeFn_hausdorffOpCLM le_rfl hΦ hA_meas (agreesWeaklyWith_restrict hagree {u | φ u ≠ 0})
    ((hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm Φ μ ν m φ Fact.out hptop hΦ hbound
      {u | φ u ≠ 0}).trans_lt hφ_fin) f

/-- Almost-everywhere representative of `hausdorffOpCLMOfBound` evaluated against any `ν'`-a.e.
equal function `g : S' → ℂ`. -/
theorem coeFn_hausdorffOpCLMOfBound_of_ae_eq [SigmaFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hptop : p ≠ ∞) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hφ : Measurable φ) (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m p < ⊤) {f : Lp ℂ p ν'} {g : S' → ℂ}
    (hfg : (f : S' → ℂ) =ᵐ[ν'] g) :
    hausdorffOpCLMOfBound hptop hΦ hA_meas hagree hφ hbound hφ_fin f =ᵐ[ν]
      hausdorffOp Φ A μ g := by
  have hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  rw [hausdorffOp_eq_restrict_ne_zero hbound g]
  exact coeFn_hausdorffOpCLM_of_ae_eq le_rfl hΦ hA_meas
    (agreesWeaklyWith_restrict hagree {u | φ u ≠ 0})
    ((hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm Φ μ ν m φ Fact.out hptop hΦ hbound
      {u | φ u ≠ 0}).trans_lt hφ_fin) hfg

/-- Operator norm bound for `hausdorffOpCLMOfBound`. -/
theorem norm_hausdorffOpCLMOfBound_le [SigmaFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hptop : p ≠ ∞) (hΦ : Measurable (Function.uncurry Φ))
    (hA_meas : Measurable (Function.uncurry A)) (hagree : AgreesWeaklyWith A μ ν ν' m)
    (hφ : Measurable φ) (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m p < ⊤) :
    ‖hausdorffOpCLMOfBound hptop hΦ hA_meas hagree hφ hbound hφ_fin‖ ≤
      (hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m p).toReal := by
  have hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  have hle := hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm Φ μ ν m φ Fact.out hptop hΦ hbound
    {u | φ u ≠ 0}
  exact (norm_hausdorffOpCLM_le le_rfl hΦ hA_meas (agreesWeaklyWith_restrict hagree _)
    (hle.trans_lt hφ_fin)).trans (ENNReal.toReal_mono hφ_fin.ne hle)

/-- `μ`-a.e. slice integrability for `hausdorffOp` under a scalar kernel bound `‖Φ u x‖ ≤ φ u`
at `p = ∞`, without assuming `[SigmaFinite μ]`. -/
theorem ae_integrable_hausdorffOp_of_bound_top [SigmaFinite ν]
    (hΦ : Measurable (Function.uncurry Φ)) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hφ : Measurable φ)
    (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m ∞ < ⊤) {f : S' → ℂ}
    (hf : MemLp f ∞ ν') :
    ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u x * f (A u x)) μ := by
  have hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  have hmix_lt : hausdorffMixedNorm Φ (μ.restrict {u | φ u ≠ 0}) ν m ∞ ∞ < ⊤ :=
    (hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm_top Φ μ ν m φ hbound _).trans_lt hφ_fin
  have hint_res := ae_integrable_hausdorffOp le_top le_rfl hΦ hA_meas
    (agreesWeaklyWith_restrict hagree _) hmix_lt hf
  filter_upwards [hint_res] with x hx
  exact IntegrableOn.integrable_of_ae_notMem_eq_zero hx
    (ae_compl_ne_zero_mul_eq_zero hbound f x)

/-- `L^∞(ν') → L^∞(ν)` seminorm bound for `hausdorffOp` under a scalar kernel bound
`‖Φ u x‖ ≤ φ u`, without assuming `[SigmaFinite μ]`. -/
theorem eLpNorm_hausdorffOp_le_of_bound_top [SigmaFinite ν]
    (hΦ : Measurable (Function.uncurry Φ)) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hφ : Measurable φ)
    (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m ∞ < ⊤) {f : S' → ℂ}
    (hf : MemLp f ∞ ν') :
    eLpNorm (hausdorffOp Φ A μ f) ∞ ν ≤
      hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m ∞ * eLpNorm f ∞ ν' := by
  have hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  have hmix_le := hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm_top Φ μ ν m φ hbound
    {u | φ u ≠ 0}
  rw [hausdorffOp_eq_restrict_ne_zero hbound f]
  exact (eLpNorm_hausdorffOp_le le_top le_rfl hΦ hA_meas (agreesWeaklyWith_restrict hagree _)
    (hmix_le.trans_lt hφ_fin) hf).trans (by gcongr)

/-- `MemLp` preservation for `hausdorffOp` at `p = ∞` under a scalar kernel bound `‖Φ u x‖ ≤ φ u`,
without assuming `[SigmaFinite μ]`. -/
theorem memLp_hausdorffOp_of_bound_top [SigmaFinite ν]
    (hΦ : Measurable (Function.uncurry Φ)) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hφ : Measurable φ)
    (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m ∞ < ⊤) {f : S' → ℂ}
    (hf : MemLp f ∞ ν') :
    MemLp (hausdorffOp Φ A μ f) ∞ ν :=
  (eLpNorm_hausdorffOp_le_of_bound_top hΦ hA_meas hagree hφ hbound hφ_fin hf).trans_lt
    (ENNReal.mul_lt_top hφ_fin hf.eLpNorm_lt_top)

/-- Bundled bounded `ℂ`-linear operator `Lp ℂ ∞ ν' →L[ℂ] Lp ℂ ∞ ν` for a kernel dominated
`μ`-a.e. by `φ : Ω → ℝ` in `L^1(μ)`, without assuming `[SigmaFinite μ]`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffOpCLMOfBoundTop [SigmaFinite ν]
    (hΦ : Measurable (Function.uncurry Φ)) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hφ : Measurable φ)
    (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m ∞ < ⊤) :
    Lp ℂ ∞ ν' →L[ℂ] Lp ℂ ∞ ν :=
  let _hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  hausdorffOpCLM le_rfl hΦ hA_meas (agreesWeaklyWith_restrict hagree {u | φ u ≠ 0})
    ((hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm_top Φ μ ν m φ hbound
      {u | φ u ≠ 0}).trans_lt hφ_fin)

/-- Almost-everywhere representative of `hausdorffOpCLMOfBoundTop`. -/
theorem coeFn_hausdorffOpCLMOfBoundTop [SigmaFinite ν]
    (hΦ : Measurable (Function.uncurry Φ)) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hφ : Measurable φ)
    (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m ∞ < ⊤) (f : Lp ℂ ∞ ν') :
    hausdorffOpCLMOfBoundTop hΦ hA_meas hagree hφ hbound hφ_fin f =ᵐ[ν]
      hausdorffOp Φ A μ f := by
  have hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  rw [hausdorffOp_eq_restrict_ne_zero hbound f]
  exact coeFn_hausdorffOpCLM le_rfl hΦ hA_meas (agreesWeaklyWith_restrict hagree {u | φ u ≠ 0})
    ((hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm_top Φ μ ν m φ hbound
      {u | φ u ≠ 0}).trans_lt hφ_fin) f

/-- Almost-everywhere representative of `hausdorffOpCLMOfBoundTop` evaluated against any `ν'`-a.e.
equal function `g : S' → ℂ`. -/
theorem coeFn_hausdorffOpCLMOfBoundTop_of_ae_eq [SigmaFinite ν]
    (hΦ : Measurable (Function.uncurry Φ)) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hφ : Measurable φ)
    (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m ∞ < ⊤) {f : Lp ℂ ∞ ν'}
    {g : S' → ℂ} (hfg : (f : S' → ℂ) =ᵐ[ν'] g) :
    hausdorffOpCLMOfBoundTop hΦ hA_meas hagree hφ hbound hφ_fin f =ᵐ[ν]
      hausdorffOp Φ A μ g := by
  have hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  rw [hausdorffOp_eq_restrict_ne_zero hbound g]
  exact coeFn_hausdorffOpCLM_of_ae_eq le_rfl hΦ hA_meas
    (agreesWeaklyWith_restrict hagree {u | φ u ≠ 0})
    ((hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm_top Φ μ ν m φ hbound
      {u | φ u ≠ 0}).trans_lt hφ_fin) hfg

/-- Operator norm bound for `hausdorffOpCLMOfBoundTop`. -/
theorem norm_hausdorffOpCLMOfBoundTop_le [SigmaFinite ν]
    (hΦ : Measurable (Function.uncurry Φ)) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hφ : Measurable φ)
    (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ φ u)
    (hφ_fin : hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m ∞ < ⊤) :
    ‖hausdorffOpCLMOfBoundTop hΦ hA_meas hagree hφ hbound hφ_fin‖ ≤
      (hausdorffOneVarNorm (fun u ↦ (φ u : ℂ)) μ m ∞).toReal := by
  have hσ : SigmaFinite (μ.restrict {u | φ u ≠ 0}) :=
    sigmaFinite_restrict_ne_zero_of_hausdorffOneVarNorm_lt_top hagree hφ hφ_fin
  have hle := hausdorffMixedNorm_restrict_le_hausdorffOneVarNorm_top Φ μ ν m φ hbound
    {u | φ u ≠ 0}
  exact (norm_hausdorffOpCLM_le le_rfl hΦ hA_meas (agreesWeaklyWith_restrict hagree _)
    (hle.trans_lt hφ_fin)).trans (ENNReal.toReal_mono hφ_fin.ne hle)

end BoundedKernelCorollary

section OneVarCorollary

variable {Ω S S' : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S']
  {Φ : Ω → ℂ} {A : Ω → S → S'} {μ : Measure Ω} {ν : Measure S} {ν' : Measure S'} {m : Ω → ℝ}

private lemma hausdorffOneVarNorm_norm_eq (Φ : Ω → ℂ) (μ : Measure Ω) (m : Ω → ℝ) (p : ℝ≥0∞) :
    hausdorffOneVarNorm (fun u ↦ ((‖Φ u‖ : ℝ) : ℂ)) μ m p = hausdorffOneVarNorm Φ μ m p := by
  have hen : ∀ u : Ω, ‖((‖Φ u‖ : ℝ) : ℂ)‖ₑ = ‖Φ u‖ₑ := fun u ↦ by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_inj, ← NNReal.coe_inj, coe_nnNorm,
      coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rcases eq_or_ne p ∞ with rfl | hptop
  · simp only [hausdorffOneVarNorm_top, hen]
  · simp only [hausdorffOneVarNorm_of_ne_top _ _ _ hptop, hen]

/-- `μ`-a.e. slice integrability for the one-variable kernel operator `hausdorffOneVarOp` for all
`1 ≤ p ≤ ∞`, without assuming `[SigmaFinite μ]`. -/
theorem ae_integrable_hausdorffOneVarOp [SigmaFinite ν] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hΦ : Measurable Φ) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hΦ_fin : hausdorffOneVarNorm Φ μ m p < ⊤)
    {f : S' → ℂ} (hf : MemLp f p ν') :
    ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u * f (A u x)) μ := by
  have hΦ2 : Measurable (Function.uncurry fun u (_ : S) ↦ Φ u) := hΦ.comp measurable_fst
  have hφ : Measurable fun u ↦ ‖Φ u‖ := hΦ.norm
  have hbound : ∀ᵐ u ∂μ, ∀ (_ : S), ‖Φ u‖ ≤ ‖Φ u‖ := .of_forall fun _ _ ↦ le_rfl
  have hφ_fin : hausdorffOneVarNorm (fun u ↦ ((‖Φ u‖ : ℝ) : ℂ)) μ m p < ⊤ := by
    rwa [hausdorffOneVarNorm_norm_eq]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact ae_integrable_hausdorffOp_of_bound_top hΦ2 hA_meas hagree hφ hbound hφ_fin hf
  · exact ae_integrable_hausdorffOp_of_bound hp hptop hΦ2 hA_meas hagree hφ hbound hφ_fin hf

/-- `L^p(ν') → L^p(ν)` seminorm bound for `hausdorffOneVarOp` for all `1 ≤ p ≤ ∞`, without
assuming `[SigmaFinite μ]`. -/
theorem eLpNorm_hausdorffOneVarOp_le [SigmaFinite ν] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hΦ : Measurable Φ) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hΦ_fin : hausdorffOneVarNorm Φ μ m p < ⊤)
    {f : S' → ℂ} (hf : MemLp f p ν') :
    eLpNorm (hausdorffOneVarOp Φ A μ f) p ν ≤ hausdorffOneVarNorm Φ μ m p * eLpNorm f p ν' := by
  have hΦ2 : Measurable (Function.uncurry fun u (_ : S) ↦ Φ u) := hΦ.comp measurable_fst
  have hφ : Measurable fun u ↦ ‖Φ u‖ := hΦ.norm
  have hbound : ∀ᵐ u ∂μ, ∀ (_ : S), ‖Φ u‖ ≤ ‖Φ u‖ := .of_forall fun _ _ ↦ le_rfl
  have hnorm_eq := hausdorffOneVarNorm_norm_eq Φ μ m p
  have hφ_fin : hausdorffOneVarNorm (fun u ↦ ((‖Φ u‖ : ℝ) : ℂ)) μ m p < ⊤ := by
    rwa [hnorm_eq]
  rw [hausdorffOneVarOp_def, ← hnorm_eq]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact eLpNorm_hausdorffOp_le_of_bound_top hΦ2 hA_meas hagree hφ hbound hφ_fin hf
  · exact eLpNorm_hausdorffOp_le_of_bound hp hptop hΦ2 hA_meas hagree hφ hbound hφ_fin hf

/-- `MemLp` preservation for `hausdorffOneVarOp` for all `1 ≤ p ≤ ∞`, without assuming
`[SigmaFinite μ]`. -/
theorem memLp_hausdorffOneVarOp [SigmaFinite ν] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hΦ : Measurable Φ) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hΦ_fin : hausdorffOneVarNorm Φ μ m p < ⊤)
    {f : S' → ℂ} (hf : MemLp f p ν') :
    MemLp (hausdorffOneVarOp Φ A μ f) p ν :=
  (eLpNorm_hausdorffOneVarOp_le hp hΦ hA_meas hagree hΦ_fin hf).trans_lt
    (ENNReal.mul_lt_top hΦ_fin hf.eLpNorm_lt_top)

private lemma hausdorffOneVarNorm_norm_lt_top {Φ : Ω → ℂ} {μ : Measure Ω} {m : Ω → ℝ} {p : ℝ≥0∞}
    (hΦ_fin : hausdorffOneVarNorm Φ μ m p < ⊤) :
    hausdorffOneVarNorm (fun u ↦ ((‖Φ u‖ : ℝ) : ℂ)) μ m p < ⊤ :=
  (hausdorffOneVarNorm_norm_eq Φ μ m p).symm ▸ hΦ_fin

private lemma measurable_oneVar_uncurry (hΦ : Measurable Φ) :
    Measurable (Function.uncurry fun u (_ : S) ↦ Φ u) :=
  hΦ.comp measurable_fst

/-- Bundled bounded `ℂ`-linear one-variable-kernel Hausdorff-type operator
`Lp ℂ p ν' →L[ℂ] Lp ℂ p ν` for all `1 ≤ p ≤ ∞`, without assuming `[SigmaFinite μ]`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffOneVarOpCLM [SigmaFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΦ : Measurable Φ) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hΦ_fin : hausdorffOneVarNorm Φ μ m p < ⊤) :
    Lp ℂ p ν' →L[ℂ] Lp ℂ p ν :=
  if hptop : p = ∞ then
    hptop ▸ hausdorffOpCLMOfBoundTop (measurable_oneVar_uncurry (S := S) hΦ) hA_meas hagree
      hΦ.norm (.of_forall fun _ _ ↦ le_rfl) (hptop ▸ hausdorffOneVarNorm_norm_lt_top hΦ_fin)
  else
    hausdorffOpCLMOfBound hptop (measurable_oneVar_uncurry (S := S) hΦ) hA_meas hagree
      hΦ.norm (.of_forall fun _ _ ↦ le_rfl) (hausdorffOneVarNorm_norm_lt_top hΦ_fin)

/-- Almost-everywhere representative of `hausdorffOneVarOpCLM` evaluated against any `ν'`-a.e. equal
function `g : S' → ℂ`. -/
theorem coeFn_hausdorffOneVarOpCLM_of_ae_eq [SigmaFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΦ : Measurable Φ) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hΦ_fin : hausdorffOneVarNorm Φ μ m p < ⊤)
    {f : Lp ℂ p ν'} {g : S' → ℂ} (hfg : (f : S' → ℂ) =ᵐ[ν'] g) :
    hausdorffOneVarOpCLM hΦ hA_meas hagree hΦ_fin f =ᵐ[ν] hausdorffOneVarOp Φ A μ g := by
  classical
  dsimp only [hausdorffOneVarOpCLM]
  split_ifs with hptop
  · subst hptop
    rw [hausdorffOneVarOp_def]
    exact coeFn_hausdorffOpCLMOfBoundTop_of_ae_eq (measurable_oneVar_uncurry (S := S) hΦ) hA_meas
      hagree hΦ.norm (.of_forall fun _ _ ↦ le_rfl) (hausdorffOneVarNorm_norm_lt_top hΦ_fin) hfg
  · rw [hausdorffOneVarOp_def]
    exact coeFn_hausdorffOpCLMOfBound_of_ae_eq hptop (measurable_oneVar_uncurry (S := S) hΦ)
      hA_meas hagree hΦ.norm (.of_forall fun _ _ ↦ le_rfl)
      (hausdorffOneVarNorm_norm_lt_top hΦ_fin) hfg

/-- Almost-everywhere representative of `hausdorffOneVarOpCLM`. -/
theorem coeFn_hausdorffOneVarOpCLM [SigmaFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΦ : Measurable Φ) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hΦ_fin : hausdorffOneVarNorm Φ μ m p < ⊤)
    (f : Lp ℂ p ν') :
    hausdorffOneVarOpCLM hΦ hA_meas hagree hΦ_fin f =ᵐ[ν] hausdorffOneVarOp Φ A μ f :=
  coeFn_hausdorffOneVarOpCLM_of_ae_eq hΦ hA_meas hagree hΦ_fin .rfl

/-- Operator norm bound for `hausdorffOneVarOpCLM`. -/
theorem norm_hausdorffOneVarOpCLM_le [SigmaFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΦ : Measurable Φ) (hA_meas : Measurable (Function.uncurry A))
    (hagree : AgreesWeaklyWith A μ ν ν' m) (hΦ_fin : hausdorffOneVarNorm Φ μ m p < ⊤) :
    ‖hausdorffOneVarOpCLM hΦ hA_meas hagree hΦ_fin‖ ≤ (hausdorffOneVarNorm Φ μ m p).toReal := by
  classical
  dsimp only [hausdorffOneVarOpCLM]
  split_ifs with hptop
  · subst hptop
    have h1 := norm_hausdorffOpCLMOfBoundTop_le (measurable_oneVar_uncurry (S := S) hΦ) hA_meas
      hagree hΦ.norm (.of_forall fun _ _ ↦ le_rfl) (hausdorffOneVarNorm_norm_lt_top hΦ_fin)
    exact h1.trans_eq (congrArg ENNReal.toReal (hausdorffOneVarNorm_norm_eq Φ μ m ∞))
  · have h1 := norm_hausdorffOpCLMOfBound_le hptop (measurable_oneVar_uncurry (S := S) hΦ) hA_meas
      hagree hΦ.norm (.of_forall fun _ _ ↦ le_rfl) (hausdorffOneVarNorm_norm_lt_top hΦ_fin)
    exact h1.trans_eq (congrArg ENNReal.toReal (hausdorffOneVarNorm_norm_eq Φ μ m p))

end OneVarCorollary

section Witness

private noncomputable def witnessKernelOneVar : ℝ → ℂ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))

private noncomputable def witnessKernelTwoVar : ℝ → ℝ → ℂ :=
  fun u x ↦ Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) u *
    Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) x

private lemma measurable_witnessKernelOneVar : Measurable witnessKernelOneVar :=
  measurable_const.indicator measurableSet_Icc

private lemma measurable_witnessKernelTwoVar :
    Measurable (Function.uncurry witnessKernelTwoVar) :=
  (measurable_witnessKernelOneVar.comp measurable_fst).mul
    (measurable_witnessKernelOneVar.comp measurable_snd)

private lemma measurable_two_mul_uncurry :
    Measurable (Function.uncurry fun (_ : ℝ) (x : ℝ) ↦ 2 * x) :=
  measurable_const.mul measurable_snd

private lemma hausdorffOneVarNorm_witness_lt_top :
    hausdorffOneVarNorm witnessKernelOneVar volume (fun _ ↦ 2) 2 < ⊤ := by
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  rw [hausdorffOneVarNorm_of_ne_top _ _ _ h2top]
  have heq : (fun u ↦ ‖witnessKernelOneVar u‖ₑ *
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 / (2 : ℝ≥0∞).toReal)))) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(1 / (2 : ℝ))))) := by
    ext u
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · simp [witnessKernelOneVar, hu]
    · simp [witnessKernelOneVar, hu]
  rw [heq, lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  exact ENNReal.ofReal_lt_top

private lemma hausdorffMixedNorm_witness_lt_top :
    hausdorffMixedNorm witnessKernelTwoVar volume volume (fun _ ↦ 2) 1 2 < ⊤ := by
  have hlt : (1 : ℝ≥0∞) < 2 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  rw [hausdorffMixedNorm_of_lt _ _ _ _ hlt h2top]
  have hexp : (1 : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ≥0∞).toReal /
      ((2 : ℝ≥0∞).toReal - (1 : ℝ≥0∞).toReal)) = 2 := by
    norm_num
  rw [hexp]
  have hsec : ∀ u : ℝ, eLpNorm (witnessKernelTwoVar u) 2 volume =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
    intro u
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · have heq : witnessKernelTwoVar u =
          Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) := by
        ext x
        simp [witnessKernelTwoVar, hu]
      rw [heq, Set.indicator_of_mem hu]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
        eLpNorm_const' (1 : ℂ) two_ne_zero h2top, eNorm_one, one_mul, Measure.restrict_apply_univ,
        Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.one_rpow]
    · have heq : witnessKernelTwoVar u = 0 := by
        ext x
        simp [witnessKernelTwoVar, hu]
      rw [heq, Set.indicator_of_notMem hu, eLpNorm_zero]
  simp_rw [hsec]
  have heq : (fun u ↦ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) u *
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 / (2 : ℝ≥0∞).toReal)))) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(1 / (2 : ℝ))))) := by
    ext u
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 <;> simp [hu]
  rw [heq, lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  exact ENNReal.ofReal_lt_top

private lemma witness_op_ne_zero {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]
    (T : Lp ℂ q (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ))
    (K : ℝ → ℝ → ℂ)
    (hcoe : ∀ (f : Lp ℂ q (volume : Measure ℝ)) (g : ℝ → ℂ),
      (f : ℝ → ℂ) =ᵐ[volume] g →
      T f =ᵐ[volume] hausdorffOp K (fun (_ : ℝ) (x : ℝ) ↦ 2 * x) volume g)
    (hval : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      hausdorffOp K (fun (_ : ℝ) (x : ℝ) ↦ 2 * x) volume
        (Set.indicator (Set.Icc (0 : ℝ) 2) (fun _ ↦ (1 : ℂ))) x = 1) :
    T ≠ 0 := by
  let g : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) 2) (fun _ ↦ (1 : ℂ))
  have hg_mem : MemLp g q (volume : Measure ℝ) :=
    memLp_indicator_const q measurableSet_Icc.nullMeasurableSet 1
      (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  let f : Lp ℂ q (volume : Measure ℝ) := hg_mem.toLp g
  have hfg := hcoe f g hg_mem.coeFn_toLp
  intro hzero
  have hf_zero : T f = 0 := by simp [hzero]
  have hae0 : (T f : ℝ → ℂ) =ᵐ[volume] 0 := by
    rw [hf_zero]
    exact Lp.coeFn_zero ℂ p volume
  have hae_eq : hausdorffOp K (fun (_ : ℝ) (x : ℝ) ↦ 2 * x) volume g =ᵐ[volume] 0 :=
    hfg.symm.trans hae0
  have hpos : 0 < volume (Set.Icc (0 : ℝ) 1) := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    exact zero_lt_one
  obtain ⟨x, hx_mem, hx_eq⟩ := ((frequently_ae_mem_iff.mpr hpos.ne').and_eventually hae_eq).exists
  rw [hval x hx_mem, Pi.zero_apply] at hx_eq
  exact one_ne_zero hx_eq

/-- Concrete bounded one-variable Hausdorff-type operator on `L²(ℝ)` with `Φ = 1_{[0, 1]}` and
`A u x = 2 * x`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffOneVarOpCLMIndicatorTwoMul :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  hausdorffOneVarOpCLM measurable_witnessKernelOneVar measurable_two_mul_uncurry
    agreesWeaklyWith_two_mul_volume hausdorffOneVarNorm_witness_lt_top

/-- The concrete one-variable operator `hausdorffOneVarOpCLMIndicatorTwoMul` is nonzero. -/
theorem hausdorffOneVarOpCLMIndicatorTwoMul_ne_zero :
    hausdorffOneVarOpCLMIndicatorTwoMul ≠ 0 := by
  refine witness_op_ne_zero hausdorffOneVarOpCLMIndicatorTwoMul
    (fun u _ ↦ witnessKernelOneVar u) (fun f g hfg ↦ ?_) (fun x hx_mem ↦ ?_)
  · dsimp only [hausdorffOneVarOpCLMIndicatorTwoMul]
    exact (coeFn_hausdorffOneVarOpCLM_of_ae_eq measurable_witnessKernelOneVar
      measurable_two_mul_uncurry agreesWeaklyWith_two_mul_volume
      hausdorffOneVarNorm_witness_lt_top hfg).trans
      (by rw [hausdorffOneVarOp_def])
  · have hx2 : 2 * x ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
    simp only [hausdorffOp_apply, smul_eq_mul, witnessKernelOneVar,
      Set.indicator_of_mem hx2, mul_one]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Complex.real_smul, mul_one,
      measureReal_def, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
      Complex.ofReal_one]

/-- Concrete bounded off-diagonal two-variable Hausdorff-type operator `L²(ℝ) →L[ℂ] L¹(ℝ)` with
`Φ(u, x) = 1_{[0, 1]}(u) 1_{[0, 1]}(x)` and `A u x = 2 * x`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffOpCLMIndicatorTwoMul :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 1 (volume : Measure ℝ) :=
  hausdorffOpCLM (p := 1) (q := 2) (by norm_num) measurable_witnessKernelTwoVar
    measurable_two_mul_uncurry agreesWeaklyWith_two_mul_volume hausdorffMixedNorm_witness_lt_top

/-- The concrete two-variable operator `hausdorffOpCLMIndicatorTwoMul` is nonzero. -/
theorem hausdorffOpCLMIndicatorTwoMul_ne_zero :
    hausdorffOpCLMIndicatorTwoMul ≠ 0 := by
  refine witness_op_ne_zero hausdorffOpCLMIndicatorTwoMul witnessKernelTwoVar
    (fun f g hfg ↦ ?_) (fun x hx_mem ↦ ?_)
  · dsimp only [hausdorffOpCLMIndicatorTwoMul]
    exact coeFn_hausdorffOpCLM_of_ae_eq (p := 1) (q := 2) (by norm_num)
      measurable_witnessKernelTwoVar measurable_two_mul_uncurry agreesWeaklyWith_two_mul_volume
      hausdorffMixedNorm_witness_lt_top hfg
  · have hx2 : 2 * x ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
    simp only [hausdorffOp_apply, smul_eq_mul, witnessKernelTwoVar,
      Set.indicator_of_mem hx_mem, Set.indicator_of_mem hx2, mul_one]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Complex.real_smul, mul_one,
      measureReal_def, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
      Complex.ofReal_one]

end Witness

end Papers.arxiv_2506_14333
