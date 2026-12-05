module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Alessandro Bondi, Nathan
   De Carvalho, Eyal Neuman, Sturmius Tuschmann, "Fredholm Approach to Nonlinear Propagator
   Models", arXiv:2503.04323 (v1), https://arxiv.org/abs/2503.04323. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04323.AprioriHelpers
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pointwise Adjoint Bounds and Future-Tail `m^{(t)}` L² Estimates

Conditional-expectation estimates for `volterraAdjoint` via `rawBackwardAbs`, future-tail process
`mProc` (`m^{(t)}_r := E[|u_r| | ℱ_t]` for `t < r`), and the coupled `L²([0, T])` / pointwise
bounds for nonlinear stochastic Fredholm solutions (`arXiv:2503.04323v1`, Section 9, lines
1608–1660).

Source discrepancies: Replaces the unamended pathwise bound on `𝐇_{φ,ϱ}^* u_hat` with the exact
`rawBackwardAbs` conditional expectation bound preserving `√(C_H^*)` (`aprioriDualConst`).
-/

public section
namespace Papers.arxiv_2503_04323
open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section PointwiseApriori
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

/-- Future-tail progressive conditional-expectation process `m^{(t)}_r := E[|v_r| | ℱ_t]` on
`{t < r}` and `0` on `{r ≤ t}`. -/
noncomputable def mProc (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    (v : ProgL2 ℱ P) (q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) : ℝ :=
  if q.1.1 < q.2 then jointAbsCE ℱ P v q else 0

/-- Definitional unfolding of `mProc`. -/
theorem mProc_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) (v : ProgL2 ℱ P)
    (q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) :
    mProc ℱ P v q = if q.1.1 < q.2 then jointAbsCE ℱ P v q else 0 := by rfl

/-- Raw backward absolute Volterra integral `∫_t^T |K(s, t)| |progRep u s ω| ds`. -/
noncomputable def rawBackwardAbs (K : ℝ → ℝ → ℝ) {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {P : Measure Ω} (u : ProgL2 ℱ P) (p : Set.Icc (0 : ℝ) T × Ω) : ℝ :=
  detBwd (fun a b ↦ |K a b|) (fun s ↦ |progRep u s p.2|) p.1

/-- Definitional unfolding of `rawBackwardAbs`. -/
theorem rawBackwardAbs_def (K : ℝ → ℝ → ℝ) {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {P : Measure Ω} (u : ProgL2 ℱ P) (p : Set.Icc (0 : ℝ) T × Ω) :
    rawBackwardAbs K u p = detBwd (fun a b ↦ |K a b|) (fun s ↦ |progRep u s p.2|) p.1 := by rfl

private theorem rawBackwardAbs_props {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (hT : 0 ≤ T) {K : ℝ → ℝ → ℝ} (hKd : IsAdmissibleDualKernel T K)
    (u : ProgL2 ℱ P) :
    Measurable (rawBackwardAbs K u) ∧ Integrable (rawBackwardAbs K u) (ambMeasure T P) := by
  let μT := timeMeasure T
  have hKm := continuous_abs.measurable.comp ((isAdmissibleDualKernel_iff T K).mp hKd).1
  have hm : Measurable (rawBackwardAbs K u) := by
    have heq : rawBackwardAbs K u = fun p ↦ ∫ s,
        (if p.1 ≤ s then |K s.1 p.1.1| * |progRep u s p.2| else 0) ∂μT := funext fun p ↦ by
      rw [rawBackwardAbs_def, detBwd_def, ← integral_indicator measurableSet_Ici]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by by_cases hs : p.1 ≤ s <;> simp [hs])
    rw [heq]; exact (Measurable.ite (measurableSet_le (measurable_fst.comp measurable_fst)
        measurable_snd)
      ((hKm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
        (continuous_abs.measurable.comp ((measurable_progRep u).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))
      measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  have hu_sq := integrable_progRep_sq u
  have hp_m : AEStronglyMeasurable (pathL2Norm u) P := by
    rw [show pathL2Norm u = fun ω ↦ Real.sqrt (pathL2Sq u ω) from funext (pathL2Norm_eq_sqrt u)]
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable
      (integrable_pathL2Sq u).aemeasurable).aestronglyMeasurable
  have hdom : Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦
      Real.sqrt (dualKernelConst T K) * pathL2Norm u p.2) (ambMeasure T P) := by
    rw [ambMeasure_def]; exact ((((memLp_two_iff_integrable_sq hp_m).mpr
      (by simpa only [sq_pathL2Norm] using integrable_pathL2Sq u)).integrable one_le_two).const_mul
      _).comp_snd μT
  have hle_om : ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ) T,
      rawBackwardAbs K u (t, ω) ≤ Real.sqrt (dualKernelConst T K) * pathL2Norm u ω := by
    filter_upwards [hu_sq.prod_left_ae, ae_om_time (progRep_ae_eq u)] with ω huω hω t
    obtain ⟨hk_int, hk_le⟩ := integrableOn_Ici_dualKernel_sq hKd t
    have hcs := (sq_integral_mul_le_two (ν := μT.restrict (Set.Ici t))
      (f := fun s ↦ |K s.1 t.1|) (g := fun s ↦ |progRep u s ω|)
      (hKm.comp (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable
      (continuous_abs.measurable.comp ((measurable_progRep u).comp
        (measurable_id.prodMk (measurable_const (a := ω))))).aestronglyMeasurable
      (by simpa only [sq_abs] using hk_int)
      (by simpa only [sq_abs] using huω.mono_measure Measure.restrict_le_self)).2
    have hiu_le : (∫ s in Set.Ici t, |progRep u s ω| ^ 2 ∂μT) ≤ pathL2Sq u ω := by
      rw [integral_congr_ae (Eventually.of_forall fun _ ↦ sq_abs _), pathL2Sq_def]
      exact (setIntegral_le_integral huω (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq
        (integral_congr_ae (hω.mono fun s hs ↦ by
          dsimp only [Function.uncurry, Prod.swap] at hs ⊢; rw [hs]))
    rw [rawBackwardAbs_def, detBwd_def, pathL2Norm_eq_sqrt,
      ← Real.sqrt_mul (dualKernelConst_nonneg hT hKd)]
    exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul (by simpa only [sq_abs] using hk_le) hiu_le
      (integral_nonneg fun _ ↦ sq_nonneg _) (dualKernelConst_nonneg hT hKd)))
  have hae_amb : ∀ᵐ p : Set.Icc (0 : ℝ) T × Ω ∂(ambMeasure T P),
      rawBackwardAbs K u p ≤ Real.sqrt (dualKernelConst T K) * pathL2Norm u p.2 := by
    rw [ambMeasure_def]
    exact ((Measure.quasiMeasurePreserving_snd (μ := μT) (ν := P)).ae hle_om).mono
      fun p hp ↦ hp p.1
  exact ⟨hm, hdom.mono' hm.aestronglyMeasurable (hae_amb.mono fun p hp ↦ by
    rw [rawBackwardAbs_def, detBwd_def, Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg
      (abs_nonneg _) (abs_nonneg _))]; rwa [rawBackwardAbs_def, detBwd_def] at hp)⟩

private theorem backward_adjoint_le_raw {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {K : ℝ → ℝ → ℝ} (hK : IsAdmissibleKernel T K)
    (hKd : IsAdmissibleDualKernel T K) (u v : ProgL2 ℱ P)
    (hraw_u_int : Integrable (rawBackwardAbs K u) (ambMeasure T P))
    (hraw_v_int : Integrable (rawBackwardAbs K v) (ambMeasure T P))
    {c : ℝ} (hvu : ∀ᵐ p ∂(ambMeasure T P), |(v : _ → ℝ) p| ≤ c * |(u : _ → ℝ) p|) :
    ∀ᵐ p ∂(ambMeasure T P), |(volterraAdjoint ℱ P hK v : _ → ℝ) p| ≤
      c * ((ambMeasure T P)[rawBackwardAbs K u | ℱ.progressive]) p := by
  let μ := timeMeasure T; have hKm := ((isAdmissibleKernel_iff T K).mp hK).1
  have hKabs_m := continuous_abs.measurable.comp hKm
  have hrep_vu : ∀ᵐ p ∂(μ.prod P), |progRep v p.1 p.2| ≤ c * |progRep u p.1 p.2| :=
    ae_amb_iff.mp ((progRep_ae_eq v).symm.mp ((progRep_ae_eq u).symm.mp
      (hvu.mono fun p hle hpu hpv ↦ by
        dsimp only [Function.uncurry] at hpu hpv; rw [← hpu, ← hpv]; exact hle)))
  have hu_sq := integrable_progRep_sq u
  have hm_set : MeasurableSet {p : Set.Icc (0 : ℝ) T × Ω |
      |progRep (volterraAdjoint ℱ P hK v) p.1 p.2| ≤
        c * ((ambMeasure T P)[rawBackwardAbs K u | ℱ.progressive]) p} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_progRep _))
      ((stronglyMeasurable_condExp.measurable.mono (progressive_le_prod ℱ) le_rfl).const_mul c)
  have hce_le : ∀ᵐ p ∂(μ.prod P), |progRep (volterraAdjoint ℱ P hK v) p.1 p.2| ≤
      c * ((ambMeasure T P)[rawBackwardAbs K u | ℱ.progressive]) p := by
    refine (Measure.ae_prod_iff_ae_ae hm_set).mpr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_amb_iff.mp (progRep_ae_eq
        (volterraAdjoint ℱ P hK v))),
      ae_time_volterraAdjoint_ae_eq_condExp_integral ℱ P hK v,
      ae_time_progCondExp_ae_eq_condExp ℱ P hraw_u_int,
      (ambMeasure_def T P ▸ hraw_u_int).prod_right_ae,
      (ambMeasure_def T P ▸ hraw_v_int).prod_right_ae]
      with t ht_rep ht_adj ht_ce htu_int htv_int
    have hg_sm : StronglyMeasurable (fun ω ↦ ∫ s in Set.Ici t, K s.1 t.1 * progRep v s ω ∂μ) := by
      rw [show (fun ω ↦ ∫ s in Set.Ici t, K s.1 t.1 * progRep v s ω ∂μ) = fun ω ↦
          ∫ s, (if t ≤ s then K s.1 t.1 * progRep v s ω else 0) ∂μ from funext fun ω ↦ by
        rw [← integral_indicator measurableSet_Ici]
        exact integral_congr_ae (Eventually.of_forall fun s ↦ by by_cases hs : t ≤ s <;> simp [hs])]
      exact (Measurable.ite (measurableSet_le measurable_const measurable_snd)
        ((hKm.comp (measurable_snd.prodMk measurable_const)).mul
          ((measurable_progRep v).comp (measurable_snd.prodMk measurable_fst)))
        measurable_const).stronglyMeasurable.integral_prod_right'
    have hg_int : Integrable (fun ω ↦ ∫ s in Set.Ici t, K s.1 t.1 * progRep v s ω ∂μ) P :=
      htv_int.mono' hg_sm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [rawBackwardAbs_def, detBwd_def]
        exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
          fun s ↦ (Real.norm_eq_abs _).trans (abs_mul _ _))))
    have hg_ae : (fun ω ↦ ∫ s in Set.Icc t.1 T, K s t.1 * evalProg v s ω) =ᵐ[P]
        fun ω ↦ ∫ s in Set.Ici t, K s.1 t.1 * progRep v s ω ∂μ := by
      filter_upwards [ae_om_time (progRep_ae_eq v)] with ω hω
      rw [← setIntegral_Ici_timeMeasure t (fun s ↦ K s t.1 * evalProg v s ω)]
      exact integral_congr_ae (ae_restrict_of_ae (hω.mono fun s hs ↦ by
        dsimp only [Function.uncurry, Prod.swap] at hs ⊢; rw [evalProg_coe, ← hs]))
    have hg_bound : ∀ᵐ ω ∂P, |∫ s in Set.Ici t, K s.1 t.1 * progRep v s ω ∂μ| ≤
        c * rawBackwardAbs K u (t, ω) := by
      filter_upwards [Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hrep_vu),
        hu_sq.prod_left_ae] with ω hω huω
      obtain ⟨hk_int, _⟩ := integrableOn_Ici_dualKernel_sq hKd t
      have hku_int := (sq_integral_mul_le_two (ν := μ.restrict (Set.Ici t))
        (f := fun s ↦ |K s.1 t.1|) (g := fun s ↦ |progRep u s ω|)
        (hKabs_m.comp (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable
        (continuous_abs.measurable.comp ((measurable_progRep u).comp
          (measurable_id.prodMk (measurable_const (a := ω))))).aestronglyMeasurable
        (by simpa only [sq_abs] using hk_int)
        (by simpa only [sq_abs] using huω.mono_measure Measure.restrict_le_self)).1
      have hkv_int : Integrable (fun s : Set.Icc (0 : ℝ) T ↦ |K s.1 t.1 * progRep v s ω|)
          (μ.restrict (Set.Ici t)) :=
        (hku_int.const_mul c).mono' ((continuous_abs.measurable.comp ((hKm.comp
          (measurable_id.prodMk (measurable_const (a := t)))).mul ((measurable_progRep v).comp
            (measurable_id.prodMk (measurable_const (a := ω))))))).aestronglyMeasurable
          (ae_restrict_of_ae (hω.mono fun s hs ↦ by
            dsimp only [Prod.swap] at hs
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, mul_left_comm]
            exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)))
      rw [rawBackwardAbs_def, detBwd_def]
      refine ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
        ((integral_mono_ae hkv_int (hku_int.const_mul c) (ae_restrict_of_ae (hω.mono fun s hs ↦ by
          dsimp only [Prod.swap] at hs; exact (abs_mul _ _).trans_le
            (mul_le_mul_of_nonneg_left hs (abs_nonneg _) |>.trans_eq (mul_left_comm _ _ _))))
          ).trans_eq (integral_const_mul _ _))
    have hce_smul := condExp_smul (μ := P) c (fun ω ↦ rawBackwardAbs K u (t, ω)) (ℱ t)
    have hce_pos := condExp_mono (m := ℱ t) hg_int (htu_int.const_mul c)
      (hg_bound.mono fun _ h ↦ (le_abs_self _).trans h)
    have hce_neg := (condExp_neg (fun ω ↦ c * rawBackwardAbs K u (t, ω)) (ℱ t)).symm.trans_le
      (condExp_mono (m := ℱ t) (htu_int.const_mul c).neg hg_int
        (hg_bound.mono fun _ h ↦ neg_le_of_abs_le h))
    filter_upwards [ht_rep, ht_adj, condExp_congr_ae (m := ℱ t) hg_ae, ht_ce, hce_smul,
      hce_pos, hce_neg] with ω h1 h2 h3 h4 hsm h5 h6
    dsimp only [Function.uncurry] at h1; rw [h1, h2, h3, abs_le]
    have hrhs : (P[fun ω ↦ c * rawBackwardAbs K u (t, ω) | ℱ t]) ω =
        c * ((ambMeasure T P)[rawBackwardAbs K u | ℱ.progressive]) (t, ω) :=
      (hsm : (P[fun ω ↦ c * rawBackwardAbs K u (t, ω) | ℱ t]) ω = _).trans
        (congrArg (c * ·) (h4 : _ = _).symm)
    exact ⟨(neg_le_neg_iff.mpr hrhs.le).trans h6, h5.trans_eq hrhs⟩
  filter_upwards [progRep_ae_eq (volterraAdjoint ℱ P hK v), ae_amb_iff.mpr hce_le]
    with p hp hle; dsimp only [Function.uncurry] at hp; rwa [← hp]

/-- Progressive conditional expectation bound on `rawBackwardAbs K u` via `mProc` and
`√(dualKernelConst T K)`. -/
theorem condExp_rawBackwardAbs_le {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (hT : 0 ≤ T) {K : ℝ → ℝ → ℝ} (hK : IsAdmissibleKernel T K)
    (hKd : IsAdmissibleDualKernel T K) (u : ProgL2 ℱ P) :
    ∀ᵐ p ∂(ambMeasure T P), ((ambMeasure T P)[rawBackwardAbs K u | ℱ.progressive]) p ≤
      Real.sqrt (dualKernelConst T K) *
        Real.sqrt (∫ s, (mProc ℱ P u (p, s)) ^ 2 ∂(timeMeasure T)) := by
  let μ := timeMeasure T
  have hKabs_m := continuous_abs.measurable.comp ((isAdmissibleKernel_iff T K).mp hK).1
  obtain ⟨_, hU_m, hF_lp2, hU_lp2, hae_ce, hU_sl⟩ := jointAbsCE_props u
  let k : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ :=
    fun q ↦ if q.1.1 < q.2 then |K q.2.1 q.1.1.1| else 0
  have hk_m3 : Measurable[m3Space ℱ] k := Measurable.ite
    (measurableSet_lt ((measurable_progressive_fst ℱ).comp
      (@measurable_fst _ _ ℱ.progressive Subtype.instMeasurableSpace))
      (@measurable_snd _ _ ℱ.progressive Subtype.instMeasurableSpace))
    (hKabs_m.comp ((@measurable_snd _ _ ℱ.progressive Subtype.instMeasurableSpace).prodMk
      ((measurable_progressive_fst ℱ).comp
        (@measurable_fst _ _ ℱ.progressive Subtype.instMeasurableSpace))))
    (@measurable_const _ _ _ (m3Space ℱ) 0)
  have hk_lp2 : MemLp k 2 ((ambMeasure T P).prod μ) :=
    memLp_two_of_slice_sq_le (hk_m3.mono (m3Space_le ℱ) le_rfl) (C := dualKernelConst T K)
      fun p ↦ by
      obtain ⟨hk_int, hk_le⟩ := integrableOn_Ici_dualKernel_sq hKd p.1
      have hdom : Integrable ((Set.Ici p.1).indicator
          (fun s : Set.Icc (0 : ℝ) T ↦ (K s.1 p.1.1) ^ 2)) μ :=
        (integrable_indicator_iff measurableSet_Ici).mpr hk_int
      have hpt : ∀ s : Set.Icc (0 : ℝ) T, (k (p, s)) ^ 2 ≤
          (Set.Ici p.1).indicator (fun s : Set.Icc (0 : ℝ) T ↦ (K s.1 p.1.1) ^ 2) s := fun s ↦ by
        dsimp only [k]; split_ifs with hps
        · rw [indicator_of_mem (show s ∈ Set.Ici p.1 from hps.le), sq_abs]
        · rw [zero_pow two_ne_zero]; exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) s
      have hs_int : Integrable (fun s ↦ (k (p, s)) ^ 2) μ := hdom.mono'
        (((hk_m3.mono (m3Space_le ℱ) le_rfl).comp
          ((measurable_const (a := p)).prodMk measurable_id)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt s))
      exact ⟨hs_int, (integral_mono hs_int hdom hpt).trans
        (by rwa [integral_indicator measurableSet_Ici])⟩
  have hswap := condExp_integral_right (ν := ambMeasure T P) (progressive_le_prod ℱ)
    hU_m hk_m3 (hF_lp2.integrable one_le_two) (hk_lp2.integrable_mul hF_lp2)
    (hk_lp2.integrable_mul hU_lp2) hae_ce
  have hraw_eq : (fun p : Set.Icc (0 : ℝ) T × Ω ↦ ∫ s, k (p, s) * |progRep u s p.2| ∂μ) =
      rawBackwardAbs K u := funext fun p ↦ by
    rw [rawBackwardAbs_def, detBwd_def, ← integral_indicator measurableSet_Ici]
    have hne : ∀ᵐ s : Set.Icc (0 : ℝ) T ∂μ, s ≠ p.1 := by
      rw [ae_iff, show {s : Set.Icc (0 : ℝ) T | ¬ s ≠ p.1} = {p.1} from Set.ext fun _ ↦ not_not]
      exact timeMeasure_singleton T p.1
    refine integral_congr_ae (hne.mono fun s hs ↦ ?_); dsimp only [k]; by_cases hlt : p.1 < s
    · simp [hlt, hlt.le]
    · simp [hlt, show s ∉ Set.Ici p.1 from fun hle ↦ hlt (lt_of_le_of_ne hle hs.symm)]
  rw [hraw_eq] at hswap
  filter_upwards [hswap.symm, hU_sl] with p hp_eq ⟨hpU_sq, _⟩
  rw [hp_eq]
  have hm_m : Measurable fun s ↦ mProc ℱ P u (p, s) := Measurable.ite
    (measurableSet_lt (measurable_const (a := p.1)) measurable_id)
    ((hU_m.mono (m3Space_le ℱ) le_rfl).comp ((measurable_const (a := p)).prodMk measurable_id))
    measurable_const
  have hm_sq : Integrable (fun s ↦ (mProc ℱ P u (p, s)) ^ 2) μ := hpU_sq.mono'
    (hm_m.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun s ↦ by
      dsimp only [mProc]; rw [Real.norm_of_nonneg (sq_nonneg _)]; split_ifs <;>
        simp [sq_nonneg])
  have hint_eq : (∫ s, k (p, s) * jointAbsCE ℱ P u (p, s) ∂μ) =
      ∫ s in Set.Ici p.1, |K s.1 p.1.1| * mProc ℱ P u (p, s) ∂μ := by
    rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_); dsimp only [k, mProc]
    by_cases hlt : p.1 < s
    · simp [hlt, hlt.le]
    · by_cases hle : p.1 ≤ s <;> simp [hlt, hle]
  rw [hint_eq]; obtain ⟨hk_int, hk_le⟩ := integrableOn_Ici_dualKernel_sq hKd p.1
  have hcs := (sq_integral_mul_le_two (ν := μ.restrict (Set.Ici p.1))
    (f := fun s ↦ |K s.1 p.1.1|) (g := fun s ↦ mProc ℱ P u (p, s))
    (hKabs_m.comp (measurable_id.prodMk (measurable_const (a := p.1)))).aestronglyMeasurable
    hm_m.aestronglyMeasurable (by simpa only [sq_abs] using hk_int)
    (hm_sq.mono_measure Measure.restrict_le_self)).2
  have hm_le := setIntegral_le_integral (s := Set.Ici p.1) hm_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact (Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul (by simpa only [sq_abs] using hk_le) hm_le
    (integral_nonneg fun _ ↦ sq_nonneg _) (dualKernelConst_nonneg hT hKd)))).trans_eq
    (Real.sqrt_mul (dualKernelConst_nonneg hT hKd) _)

private theorem forward_op_abs_le_detFwd {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] {M : ℝ → ℝ → ℝ} (hM : IsAdmissibleKernel T M)
    (u : ProgL2 ℱ P) : ∀ᵐ p ∂(ambMeasure T P), |(volterraOp ℱ P hM u : _ → ℝ) p| ≤
      detFwd (fun a b ↦ |M a b|) (fun s ↦ |progRep u s p.2|) p.1 := by
  let μT := timeMeasure T; let μ := ambMeasure T P
  have hrep : ∀ᵐ p ∂μ, ∀ᵐ s ∂μT, Function.uncurry (progRep u) (s, p.2) = (u : _ → ℝ) (s, p.2) :=
    ae_amb_iff.mpr ((Measure.quasiMeasurePreserving_snd (μ := μT) (ν := P)).tendsto_ae
      (ae_om_time (progRep_ae_eq u)))
  filter_upwards [volterraOp_coeFn ℱ P hM u, hrep] with p hp hs_eq
  rw [hp, detFwd_def, ← setIntegral_Iic_timeMeasure p.1 (fun s ↦ M p.1.1 s * evalProg u s p.2)]
  have heq : (∫ s in Set.Iic p.1, M p.1.1 s.1 * evalProg u s.1 p.2 ∂μT) =
      ∫ s in Set.Iic p.1, M p.1.1 s.1 * progRep u s p.2 ∂μT :=
    integral_congr_ae (ae_restrict_of_ae (hs_eq.mono fun s hs ↦ by
      dsimp only [Function.uncurry, Prod.swap] at hs; dsimp only; rw [evalProg_coe, ← hs]))
  have hn : |∫ s in Set.Iic p.1, M p.1.1 s.1 * progRep u s p.2 ∂μT| ≤
      ∫ s in Set.Iic p.1, |M p.1.1 s.1 * progRep u s p.2| ∂μT :=
    (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
  rw [heq]; exact hn.trans_eq (integral_congr_ae (Eventually.of_forall fun _ ↦ abs_mul _ _))

private theorem condExp_ind_lt_jointAbsCE {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (v : ProgL2 ℱ P) :
    let μT := timeMeasure T; let μ := ambMeasure T P; let μ3 := μ.prod μT
    let Φ_v : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ :=
      fun q ↦ if q.1.1 < q.2 then |progRep v q.2 q.1.2| else 0
    MemLp Φ_v 2 μ3 ∧ (μ3[Φ_v | m3Space ℱ] =ᵐ[μ3] mProc ℱ P v) ∧
      ∀ᵐ p ∂μ, MemLpTwoLe μT (fun r ↦ μ3[Φ_v | m3Space ℱ] (p, r))
        (Real.sqrt ((μ[fun p ↦ pathL2Sq v p.2 | ℱ.progressive]) p)) := by
  intro μT μ μ3 Φ_v
  obtain ⟨_, _, hF_lp2, _, hae_ce, hU_sl⟩ := jointAbsCE_props v
  have hS_lt : MeasurableSet[m3Space ℱ]
      {q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T | q.1.1 < q.2} :=
    measurableSet_lt ((measurable_progressive_fst ℱ).comp
      (@measurable_fst _ _ ℱ.progressive Subtype.instMeasurableSpace))
      (@measurable_snd _ _ ℱ.progressive Subtype.instMeasurableSpace)
  have hΦ_eq : Φ_v = {q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T | q.1.1 < q.2}.indicator
      (fun q ↦ |progRep v q.2 q.1.2|) := by
    ext q; dsimp only [Φ_v]; by_cases h : q.1.1 < q.2 <;> simp [h]
  have hΦ_lp2 : MemLp Φ_v 2 μ3 :=
    hΦ_eq ▸ hF_lp2.indicator (m3Space_le ℱ _ hS_lt).nullMeasurableSet
  have hce_Φ : μ3[Φ_v | m3Space ℱ] =ᵐ[μ3] mProc ℱ P v := by
    rw [hΦ_eq]
    refine (condExp_indicator (m := m3Space ℱ) (hF_lp2.integrable one_le_two) hS_lt).trans ?_
    filter_upwards [hae_ce] with q hq
    dsimp only [mProc]; by_cases h : q.1.1 < q.2 <;> simp [h, hq]
  refine ⟨hΦ_lp2, hce_Φ, ?_⟩
  have hm_ce : Measurable (μ3[Φ_v | m3Space ℱ]) :=
    stronglyMeasurable_condExp.measurable.mono (m3Space_le ℱ) le_rfl
  filter_upwards [hU_sl, Measure.ae_ae_of_ae_prod hce_Φ,
    (hΦ_lp2.condExp (p := 2) one_le_two).integrable_sq.prod_right_ae]
    with p ⟨hpU_sq, hpU_le⟩ hp_eq hpC_sq
  have hm_r : AEStronglyMeasurable (fun r ↦ μ3[Φ_v | m3Space ℱ] (p, r)) μT :=
    (hm_ce.comp ((measurable_const (a := p)).prodMk measurable_id)).aestronglyMeasurable
  refine memLpTwoLe_of_sqrt hm_r hpC_sq (Real.sqrt_le_sqrt ?_)
  have heq : (∫ r, (μ3[Φ_v | m3Space ℱ] (p, r)) ^ 2 ∂μT) = ∫ r, (mProc ℱ P v (p, r)) ^ 2 ∂μT :=
    integral_congr_ae (hp_eq.mono fun r hr ↦ by dsimp only at hr ⊢; rw [hr])
  rw [heq]
  have hm_sq : Integrable (fun r ↦ (mProc ℱ P v (p, r)) ^ 2) μT :=
    hpC_sq.congr (hp_eq.mono fun r hr ↦ by dsimp only at hr ⊢; rw [hr])
  exact (integral_mono_ae hm_sq hpU_sq (Eventually.of_forall fun r ↦ by
    dsimp only [mProc]; split_ifs <;> simp [sq_nonneg])).trans hpU_le

private theorem condExp_m3_kernel_mul_eq {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (u : ProgL2 ℱ P)
    {k : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T → ℝ}
    (hk_m4 : Measurable[m4Space ℱ] k)
    (hk_lp2 : MemLp k 2 (((ambMeasure T P).prod (timeMeasure T)).prod (timeMeasure T))) :
    let μ3 := (ambMeasure T P).prod (timeMeasure T); let μT := timeMeasure T
    Integrable (fun q3 ↦ ∫ s, k (q3, s) * |progRep u s q3.1.2| ∂μT) μ3 ∧
      μ3[fun q3 ↦ ∫ s, k (q3, s) * |progRep u s q3.1.2| ∂μT | m3Space ℱ] =ᵐ[μ3]
        fun q3 ↦ ∫ s, k (q3, s) * jointAbsCE ℱ P u (q3.1, s) ∂μT := by
  intro μ3 μT
  obtain ⟨_, hU_m, _, _, _, _⟩ := jointAbsCE_props u
  obtain ⟨hgF_lp2, hgU_lp2, hce4⟩ := condExp_lift_m4 u
  have hkF_int := hk_lp2.integrable_mul hgF_lp2
  have hkU_int := hk_lp2.integrable_mul hgU_lp2
  have hU4_m : Measurable[m4Space ℱ]
      (fun q4 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T ↦
        jointAbsCE ℱ P u (q4.1.1, q4.2)) :=
    hU_m.comp (((@measurable_fst _ _ ℱ.progressive Subtype.instMeasurableSpace).comp
      (@measurable_fst _ _ (m3Space ℱ) Subtype.instMeasurableSpace)).prodMk
      (@measurable_snd _ _ (m3Space ℱ) Subtype.instMeasurableSpace))
  exact ⟨hkF_int.integral_prod_left,
    (condExp_integral_right (ν := μ3) (m3Space_le ℱ) hU4_m hk_m4
      (hgF_lp2.integrable one_le_two) hkF_int hkU_int hce4).symm⟩

/-- Coupled `L²([0, T])` bound on `mProc ℱ P u_hat` together with the pointwise `(dt ⊗ P)`-a.e.
bound on `|u_hat|` for any nonlinear Fredholm solution under `2 √T C̃_{H,G} < γ`. -/
theorem mProc_L2_bound {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (hT : 0 < T) {X₀ γ φ ϱ : ℝ} (hγ : 0 < γ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (hGd : IsAdmissibleDualKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g u_hat : ProgL2 ℱ P)
    (h_slip : 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h < γ)
    (hu : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat) :
    let α_tilde := effectiveSignal ℱ P X₀ φ ϱ α
    let hg := compProgL2 ℱ P hh.hasLinearGrowth g
    let K := derivSupNorm h; let C_HG := aprioriForwardConst T φ ϱ G h
    (∀ᵐ p ∂(ambMeasure T P), Real.sqrt (∫ s, (mProc ℱ P u_hat (p, s)) ^ 2 ∂(timeMeasure T)) ≤
      (γ - 2 * Real.sqrt T * C_HG)⁻¹ *
        (Real.sqrt (((ambMeasure T P)[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive]) p) +
          Real.sqrt (((ambMeasure T P)[fun p ↦ pathL2Sq hg p.2 | ℱ.progressive]) p) +
          Real.sqrt T * C_HG * runningNorm u_hat p)) ∧
      (∀ᵐ p ∂(ambMeasure T P), |(u_hat : _ → ℝ) p| ≤ γ⁻¹ * (|(α_tilde : _ → ℝ) p| +
        |(hg : _ → ℝ) p| +
        detFwd (fun a b ↦ |penaltyKernel T φ ϱ a b|) (fun s ↦ |progRep u_hat s p.2|) p.1 +
        K * detFwd (fun a b ↦ |G a b|) (fun s ↦ |progRep u_hat s p.2|) p.1 +
        (((ambMeasure T P)[rawBackwardAbs (penaltyKernel T φ ϱ) u_hat | ℱ.progressive]) p +
          K * ((ambMeasure T P)[rawBackwardAbs G u_hat | ℱ.progressive]) p))) := by
  intro α_tilde hg K C_HG
  let H := penaltyKernel T φ ϱ
  have hH := isAdmissibleKernel_penaltyKernel T φ ϱ
  have hHd := isAdmissibleDualKernel_penaltyKernel T φ ϱ
  let μT := timeMeasure T; let μ := ambMeasure T P; let μ3 := μ.prod μT; let μ4 := μ3.prod μT
  have hK_nn : 0 ≤ K := derivSupNorm_nonneg hh
  have hrawHu := rawBackwardAbs_props hT.le hHd u_hat
  have hrawGu := rawBackwardAbs_props hT.le hGd u_hat
  let mulU := mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh)
    (distortionProcess ℱ P hG g u_hat) u_hat
  have hrawGmul := rawBackwardAbs_props hT.le hGd mulU
  have hmul_le : ∀ᵐ p ∂μ, |(mulU : _ → ℝ) p| ≤ K * |(u_hat : _ → ℝ) p| :=
    (mulBoundedProgL2_coeFn ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh)
      (distortionProcess ℱ P hG g u_hat) u_hat).mono fun p hp ↦ by
      rw [hp, abs_mul]; exact mul_le_mul_of_nonneg_right (abs_deriv_le_derivSupNorm hh _)
        (abs_nonneg _)
  have hadjH := backward_adjoint_le_raw hH hHd u_hat u_hat hrawHu.2 hrawHu.2
    (Eventually.of_forall fun p ↦ (one_mul _).symm.le)
  simp only [one_mul] at hadjH
  have hadjG := backward_adjoint_le_raw hG hGd u_hat mulU hrawGu.2 hrawGmul.2 hmul_le
  have hcomp_bnd : ∀ᵐ p ∂μ,
      |(compProgL2 ℱ P hh.hasLinearGrowth (distortionProcess ℱ P hG g u_hat) : _ → ℝ) p| ≤
        |(hg : _ → ℝ) p| + K * detFwd (fun a b ↦ |G a b|)
          (fun s ↦ |progRep u_hat s p.2|) p.1 := by
    let z := distortionProcess ℱ P hG g u_hat
    filter_upwards [compProgL2_coeFn ℱ P hh.hasLinearGrowth z,
      compProgL2_coeFn ℱ P hh.hasLinearGrowth g, Lp.coeFn_add (g : Lp ℝ 2 μ)
        (volterraOp ℱ P hG u_hat : Lp ℝ 2 μ), forward_op_abs_le_detFwd hG u_hat]
      with p hcz hcg hz hG_bnd
    change |(compProgL2 ℱ P hh.hasLinearGrowth z : _ → ℝ) p| ≤ _
    rw [hcz]
    have htri : |h ((z : _ → ℝ) p)| ≤
        |h ((g : _ → ℝ) p)| + |h ((z : _ → ℝ) p) - h ((g : _ → ℝ) p)| := by
      have := abs_add_le (h ((g : _ → ℝ) p)) (h ((z : _ → ℝ) p) - h ((g : _ → ℝ) p))
      rwa [add_sub_cancel] at this
    refine htri.trans (add_le_add (by rw [hcg]) ?_)
    have hlip := abs_sub_le_derivSupNorm hh ((z : _ → ℝ) p) ((g : _ → ℝ) p)
    have hz' : (z : _ → ℝ) p = (g : _ → ℝ) p + (volterraOp ℱ P hG u_hat : _ → ℝ) p := by
      have hz0 : ((g + volterraOp ℱ P hG u_hat : ProgL2 ℱ P) : _ → ℝ) p = _ := hz
      dsimp only [z]; rw [distortionProcess_def]; exact hz0
    rw [show (z : _ → ℝ) p - (g : _ → ℝ) p = (volterraOp ℱ P hG u_hat : _ → ℝ) p by rw [hz']; ring]
      at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hG_bnd hK_nn)
  have hsol_pt : ∀ᵐ p ∂μ, γ * |(u_hat : _ → ℝ) p| ≤ |(α_tilde : _ → ℝ) p| + |(hg : _ → ℝ) p| +
      detFwd (fun a b ↦ |H a b|) (fun s ↦ |progRep u_hat s p.2|) p.1 +
      K * detFwd (fun a b ↦ |G a b|) (fun s ↦ |progRep u_hat s p.2|) p.1 +
      ((μ[rawBackwardAbs H u_hat | ℱ.progressive]) p +
        K * (μ[rawBackwardAbs G u_hat | ℱ.progressive]) p) := by
    have hfred := (isFredholmSolution_iff ℱ P X₀ γ φ ϱ hG hh α g u_hat).mp hu
    filter_upwards [Lp.coeFn_add ((γ • u_hat + nonlinearOp ℱ P hG hh g u_hat +
        volterraOp ℱ P hH u_hat : ProgL2 ℱ P) : Lp ℝ 2 μ)
        (volterraAdjoint ℱ P hH u_hat : Lp ℝ 2 μ),
      Lp.coeFn_add ((γ • u_hat + nonlinearOp ℱ P hG hh g u_hat : ProgL2 ℱ P) : Lp ℝ 2 μ)
        (volterraOp ℱ P hH u_hat : Lp ℝ 2 μ),
      Lp.coeFn_add ((γ • u_hat : ProgL2 ℱ P) : Lp ℝ 2 μ)
        (nonlinearOp ℱ P hG hh g u_hat : Lp ℝ 2 μ),
      Lp.coeFn_add ((compProgL2 ℱ P hh.hasLinearGrowth (distortionProcess ℱ P hG g u_hat) :
        ProgL2 ℱ P) : Lp ℝ 2 μ) (volterraAdjoint ℱ P hG mulU : Lp ℝ 2 μ),
      Lp.coeFn_smul γ (u_hat : Lp ℝ 2 μ), forward_op_abs_le_detFwd hH u_hat,
      hcomp_bnd, hadjH, hadjG] with p h1 h2 h3 h4 hs hH_b hC_b hHa hGa
    have hγu : γ * (u_hat : _ → ℝ) p = (α_tilde : _ → ℝ) p -
        ((compProgL2 ℱ P hh.hasLinearGrowth (distortionProcess ℱ P hG g u_hat) : _ → ℝ) p +
          (volterraAdjoint ℱ P hG mulU : _ → ℝ) p +
          (volterraOp ℱ P hH u_hat : _ → ℝ) p + (volterraAdjoint ℱ P hH u_hat : _ → ℝ) p) := by
      have heq_p : ((γ • u_hat + nonlinearOp ℱ P hG hh g u_hat + volterraOp ℱ P hH u_hat +
          volterraAdjoint ℱ P hH u_hat : ProgL2 ℱ P) : _ → ℝ) p = (α_tilde : _ → ℝ) p := by
        rw [hfred]
      have h1' : ((γ • u_hat + nonlinearOp ℱ P hG hh g u_hat + volterraOp ℱ P hH u_hat +
          volterraAdjoint ℱ P hH u_hat : ProgL2 ℱ P) : _ → ℝ) p =
          ((γ • u_hat + nonlinearOp ℱ P hG hh g u_hat + volterraOp ℱ P hH u_hat :
            ProgL2 ℱ P) : _ → ℝ) p + (volterraAdjoint ℱ P hH u_hat : _ → ℝ) p := by
        dsimp only [Pi.add_apply] at h1; exact h1
      have h2' : ((γ • u_hat + nonlinearOp ℱ P hG hh g u_hat + volterraOp ℱ P hH u_hat :
            ProgL2 ℱ P) : _ → ℝ) p =
          ((γ • u_hat + nonlinearOp ℱ P hG hh g u_hat : ProgL2 ℱ P) : _ → ℝ) p +
            (volterraOp ℱ P hH u_hat : _ → ℝ) p := by
        dsimp only [Pi.add_apply] at h2; exact h2
      have h3' : ((γ • u_hat + nonlinearOp ℱ P hG hh g u_hat : ProgL2 ℱ P) : _ → ℝ) p =
          (γ • u_hat : _ → ℝ) p + (nonlinearOp ℱ P hG hh g u_hat : _ → ℝ) p := by
        dsimp only [Pi.add_apply] at h3; exact h3
      have hs' : (γ • u_hat : _ → ℝ) p = γ * (u_hat : _ → ℝ) p := by
        dsimp only [Pi.smul_apply, smul_eq_mul] at hs; exact hs
      have h4' : (nonlinearOp ℱ P hG hh g u_hat : _ → ℝ) p =
          (compProgL2 ℱ P hh.hasLinearGrowth (distortionProcess ℱ P hG g u_hat) : _ → ℝ) p +
            (volterraAdjoint ℱ P hG mulU : _ → ℝ) p := by
        rw [nonlinearOp_def]; dsimp only [Pi.add_apply] at h4; exact h4
      linarith
    rw [show γ * |(u_hat : _ → ℝ) p| = |γ * (u_hat : _ → ℝ) p| by rw [abs_mul, abs_of_pos hγ], hγu]
    have htri : |(α_tilde : _ → ℝ) p -
        ((compProgL2 ℱ P hh.hasLinearGrowth (distortionProcess ℱ P hG g u_hat) : _ → ℝ) p +
          (volterraAdjoint ℱ P hG mulU : _ → ℝ) p +
          (volterraOp ℱ P hH u_hat : _ → ℝ) p + (volterraAdjoint ℱ P hH u_hat : _ → ℝ) p)| ≤
        |(α_tilde : _ → ℝ) p| +
          (|(hg : _ → ℝ) p| + K * detFwd (fun a b ↦ |G a b|) (fun s ↦ |progRep u_hat s p.2|) p.1 +
            K * ((ambMeasure T P)[rawBackwardAbs G u_hat | ℱ.progressive]) p +
            detFwd (fun a b ↦ |H a b|) (fun s ↦ |progRep u_hat s p.2|) p.1 +
            ((ambMeasure T P)[rawBackwardAbs H u_hat | ℱ.progressive]) p) := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add hC_b hGa)) hH_b)) hHa)
    linarith
  refine ⟨?_, hsol_pt.mono fun p hp ↦ (le_inv_mul_iff₀ hγ).mpr (by linarith)⟩
  obtain ⟨hU_nn, hU_m, _, hU_lp2, _, _⟩ := jointAbsCE_props u_hat
  let e3 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) ≃ᵐ
      Set.Icc (0 : ℝ) T × (Set.Icc (0 : ℝ) T × Ω) :=
    MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)
  have he3_mp : MeasurePreserving e3 μ3 (μT.prod μ) := by
    change MeasurePreserving e3 (μ.prod μT) (μT.prod μ)
    rw [show μ = μT.prod P from ambMeasure_def T P]
    exact ((MeasurePreserving.id μT).prod (Measure.measurePreserving_swap (μ := P) (ν := μT))).comp
      (measurePreserving_prodAssoc μT P μT)
  have hqmp_pull : QuasiMeasurePreserving
      (fun q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T ↦ (q.2, q.1.2)) μ3 μ :=
    (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := μ)).comp he3_mp.quasiMeasurePreserving
  have hrun := runningNorm_props hT.le u_hat; have hu_sq := integrable_progRep_sq u_hat
  have hsplit_fw : ∀ {M : ℝ → ℝ → ℝ}, IsAdmissibleKernel T M → ∀ᵐ q ∂μ3, q.1.1 < q.2 →
      detFwd (fun a b ↦ |M a b|) (fun s ↦ |progRep u_hat s q.1.2|) q.2 ≤
        Real.sqrt (kernelConst T M) * runningNorm u_hat q.1 +
        ∫ s in Set.Ioc q.1.1 q.2, |M q.2.1 s.1| * |progRep u_hat s q.1.2| ∂μT := by
    intro M hM
    have hMabs_m := continuous_abs.measurable.comp ((isAdmissibleKernel_iff T M).mp hM).1
    have hqmp_snd : QuasiMeasurePreserving Prod.snd μ P := by
      change QuasiMeasurePreserving Prod.snd (ambMeasure T P) P
      rw [ambMeasure_def]; exact Measure.quasiMeasurePreserving_snd
    have hqmp_om : QuasiMeasurePreserving
        (fun q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T ↦ q.1.2) μ3 P :=
      hqmp_snd.comp Measure.quasiMeasurePreserving_fst
    filter_upwards [hqmp_om.tendsto_ae ((hrun.2.2.2 hM).and hu_sq.prod_left_ae)]
      with q ⟨hq_r, hq_sq⟩ htr
    obtain ⟨hk_int, _⟩ := integrableOn_Iic_kernel_sq hM q.2
    have hprod_r := (sq_integral_mul_le_two (ν := μT.restrict (Set.Iic q.2))
      (f := fun s ↦ |M q.2.1 s.1|) (g := fun s ↦ |progRep u_hat s q.1.2|)
      (hMabs_m.comp ((measurable_const (a := q.2)).prodMk measurable_id)).aestronglyMeasurable
      (continuous_abs.measurable.comp ((measurable_progRep u_hat).comp
        (measurable_id.prodMk (measurable_const (a := q.1.2))))).aestronglyMeasurable
      (by simpa only [sq_abs] using hk_int)
      (by simpa only [sq_abs] using hq_sq.mono_measure Measure.restrict_le_self)).1
    rw [detFwd_def, (Set.Iic_union_Ioc_eq_Iic htr.le).symm,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hprod_r.mono_measure (Measure.restrict_mono (Set.Iic_subset_Iic.mpr htr.le) le_rfl))
        (hprod_r.mono_measure (Measure.restrict_mono Set.Ioc_subset_Iic_self le_rfl))]
    dsimp only at hq_r
    have hadd := add_le_add (hq_r q.1.1 q.2 htr)
      (le_refl (∫ s in Set.Ioc q.1.1 q.2, |M q.2.1 s.1| * |progRep u_hat s q.1.2| ∂μT))
    dsimp only [μT] at hadd ⊢
    exact hadd
  let Φ_u : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ :=
    fun q ↦ if q.1.1 < q.2 then |progRep u_hat q.2 q.1.2| else 0
  let Φ_α : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ :=
    fun q ↦ if q.1.1 < q.2 then |progRep α_tilde q.2 q.1.2| else 0
  let Φ_g : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ :=
    fun q ↦ if q.1.1 < q.2 then |progRep hg q.2 q.1.2| else 0
  let Φ_run : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ :=
    fun q ↦ if q.1.1 < q.2 then C_HG * runningNorm u_hat q.1 else 0
  let rawFwdH : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ := fun q ↦
    if q.1.1 < q.2 then ∫ s in Set.Ioc q.1.1 q.2, |H q.2.1 s.1| * |progRep u_hat s q.1.2| ∂μT else 0
  let rawFwdG : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ := fun q ↦
    if q.1.1 < q.2 then ∫ s in Set.Ioc q.1.1 q.2, |G q.2.1 s.1| * |progRep u_hat s q.1.2| ∂μT else 0
  let ceBwdH_q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ := fun q ↦
    if q.1.1 < q.2 then (μ[rawBackwardAbs H u_hat | ℱ.progressive]) (q.2, q.1.2) else 0
  let ceBwdG_q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ := fun q ↦
    if q.1.1 < q.2 then (μ[rawBackwardAbs G u_hat | ℱ.progressive]) (q.2, q.1.2) else 0
  have hC_nn := aprioriForwardConst_nonneg T φ ϱ G hh
  have hle_q : ∀ᵐ q ∂μ3, γ * Φ_u q ≤
      Φ_α q + Φ_g q + Φ_run q + (rawFwdH q + K * rawFwdG q) + (ceBwdH_q q + K * ceBwdG_q q) := by
    filter_upwards [hqmp_pull.tendsto_ae hsol_pt, hqmp_pull.tendsto_ae (progRep_ae_eq u_hat),
      hqmp_pull.tendsto_ae (progRep_ae_eq α_tilde), hqmp_pull.tendsto_ae (progRep_ae_eq hg),
      hsplit_fw hH, hsplit_fw hG] with q hq hru hrα hrg hfH hfG
    dsimp only [Φ_u, Φ_α, Φ_g, Φ_run, rawFwdH, rawFwdG, ceBwdH_q, ceBwdG_q]
    by_cases htr : q.1.1 < q.2
    · simp only [htr, ↓reduceIte]
      have hru' : progRep u_hat q.2 q.1.2 = (u_hat : _ → ℝ) (q.2, q.1.2) := hru
      have hrα' : progRep α_tilde q.2 q.1.2 = (α_tilde : _ → ℝ) (q.2, q.1.2) := hrα
      have hrg' : progRep hg q.2 q.1.2 = (hg : _ → ℝ) (q.2, q.1.2) := hrg
      rw [hru', hrα', hrg']
      have hC_eq : Real.sqrt (kernelConst T H) * runningNorm u_hat q.1 +
          K * (Real.sqrt (kernelConst T G) * runningNorm u_hat q.1) =
          C_HG * runningNorm u_hat q.1 := by
        dsimp only [C_HG]; rw [aprioriForwardConst_def]; ring
      have hq' : γ * |(u_hat : _ → ℝ) (q.2, q.1.2)| ≤ _ := hq
      linarith [hfH htr, mul_le_mul_of_nonneg_left (hfG htr) hK_nn]
    · simp [htr]
  obtain ⟨hΦ_u_lp2, hce_u, _⟩ := condExp_ind_lt_jointAbsCE u_hat
  obtain ⟨hΦ_α_lp2, _, hα_sl⟩ := condExp_ind_lt_jointAbsCE α_tilde
  obtain ⟨hΦ_g_lp2, _, hg_sl⟩ := condExp_ind_lt_jointAbsCE hg
  have hS_lt_m3 : MeasurableSet[m3Space ℱ]
      {q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T | q.1.1 < q.2} :=
    measurableSet_lt ((measurable_progressive_fst ℱ).comp
      (@measurable_fst _ _ ℱ.progressive Subtype.instMeasurableSpace))
      (@measurable_snd _ _ ℱ.progressive Subtype.instMeasurableSpace)
  have hΦ_run_m3 : Measurable[m3Space ℱ] Φ_run := Measurable.ite hS_lt_m3
    ((hrun.1.comp (@measurable_fst _ _ ℱ.progressive
      Subtype.instMeasurableSpace)).const_mul C_HG) (@measurable_const _ _ _ (m3Space ℱ) 0)
  have hΦ_run_int : Integrable Φ_run μ3 := ((hrun.2.1.const_mul C_HG).comp_fst μT).mono'
    (hΦ_run_m3.mono (m3Space_le ℱ) le_rfl).aestronglyMeasurable (Eventually.of_forall fun q ↦ by
      dsimp only [Φ_run]; rw [Real.norm_eq_abs]; split_ifs
      · rw [abs_mul, abs_of_nonneg hC_nn, abs_of_nonneg (runningNorm_nonneg _ _)]
      · rw [abs_zero]; exact mul_nonneg hC_nn (runningNorm_nonneg _ _))
  have hlt1_m4 : MeasurableSet[m4Space ℱ]
      {q4 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T |
        q4.1.1.1 < q4.1.2} :=
    hS_lt_m3.preimage (@measurable_fst _ _ (m3Space ℱ) Subtype.instMeasurableSpace)
  have hfwd_prep : ∀ {M : ℝ → ℝ → ℝ}, IsAdmissibleKernel T M →
      Integrable (fun q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T ↦
        if q.1.1 < q.2 then ∫ s in Set.Ioc q.1.1 q.2, |M q.2.1 s.1| * |progRep u_hat s q.1.2| ∂μT
        else 0) μ3 ∧
      μ3[fun q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T ↦
        if q.1.1 < q.2 then ∫ s in Set.Ioc q.1.1 q.2, |M q.2.1 s.1| * |progRep u_hat s q.1.2| ∂μT
        else 0 | m3Space ℱ] =ᵐ[μ3] fun q ↦
        if q.1.1 < q.2 then detFwd (fun a b ↦ |M a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2
        else 0 := fun {M} hM ↦ by
    have hMabs_m := continuous_abs.measurable.comp ((isAdmissibleKernel_iff T M).mp hM).1
    let kM : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T → ℝ := fun q4 ↦
      if q4.1.1.1 < q4.1.2 ∧ q4.1.1.1 < q4.2 ∧ q4.2 ≤ q4.1.2 then |M q4.1.2.1 q4.2.1| else 0
    have hlt2_m4 : MeasurableSet[m4Space ℱ]
        {q4 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T |
          q4.1.1.1 < q4.2} :=
      measurableSet_lt ((measurable_progressive_fst ℱ).comp
        ((@measurable_fst _ _ ℱ.progressive Subtype.instMeasurableSpace).comp
          (@measurable_fst _ _ (m3Space ℱ) Subtype.instMeasurableSpace)))
        (@measurable_snd _ _ (m3Space ℱ) Subtype.instMeasurableSpace)
    have hle3_m4 : MeasurableSet[m4Space ℱ]
        {q4 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T |
          q4.2 ≤ q4.1.2} :=
      measurableSet_le (@measurable_snd _ _ (m3Space ℱ) Subtype.instMeasurableSpace)
        ((@measurable_snd _ _ ℱ.progressive Subtype.instMeasurableSpace).comp
          (@measurable_fst _ _ (m3Space ℱ) Subtype.instMeasurableSpace))
    have hkM_m4 : Measurable[m4Space ℱ] kM := Measurable.ite (hlt1_m4.inter (hlt2_m4.inter hle3_m4))
      (hMabs_m.comp (((@measurable_snd _ _ ℱ.progressive Subtype.instMeasurableSpace).comp
        (@measurable_fst _ _ (m3Space ℱ) Subtype.instMeasurableSpace)).prodMk
        (@measurable_snd _ _ (m3Space ℱ) Subtype.instMeasurableSpace)))
      (@measurable_const _ _ _ (m4Space ℱ) 0)
    have hkM_lp2 : MemLp kM 2 μ4 :=
      memLp_two_of_slice_sq_le (hkM_m4.mono (m4Space_le ℱ) le_rfl) (C := kernelConst T M)
        fun q3 ↦ by
        obtain ⟨hk_int, hk_le⟩ := integrableOn_Iic_kernel_sq hM q3.2
        have hdom : Integrable ((Set.Iic q3.2).indicator
            (fun s : Set.Icc (0 : ℝ) T ↦ (M q3.2.1 s.1) ^ 2)) μT :=
          (integrable_indicator_iff measurableSet_Iic).mpr hk_int
        have hpt : ∀ s : Set.Icc (0 : ℝ) T, (kM (q3, s)) ^ 2 ≤
            (Set.Iic q3.2).indicator (fun s : Set.Icc (0 : ℝ) T ↦ (M q3.2.1 s.1) ^ 2) s :=
          fun s ↦ by
          dsimp only [kM]; split_ifs with h <;>
            [rw [indicator_of_mem (show s ∈ Set.Iic q3.2 from h.2.2), sq_abs];
             exact (zero_pow two_ne_zero).trans_le (indicator_nonneg (fun _ _ ↦ sq_nonneg _) s)]
        have hs_int : Integrable (fun s ↦ (kM (q3, s)) ^ 2) μT := hdom.mono'
          (((hkM_m4.mono (m4Space_le ℱ) le_rfl).comp
            ((measurable_const (a := q3)).prodMk measurable_id)).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt s))
        exact ⟨hs_int, (integral_mono hs_int hdom hpt).trans
          (by rwa [integral_indicator measurableSet_Iic])⟩
    obtain ⟨h_int, h_ce⟩ := condExp_m3_kernel_mul_eq u_hat hkM_m4 hkM_lp2
    have hraw_eq : (fun q3 ↦ ∫ s, kM (q3, s) * |progRep u_hat s q3.1.2| ∂μT) = fun q3 ↦
        if q3.1.1 < q3.2 then
          ∫ s in Set.Ioc q3.1.1 q3.2, |M q3.2.1 s.1| * |progRep u_hat s q3.1.2| ∂μT
        else 0 := funext fun q3 ↦ by
      dsimp only [kM]; split_ifs with h1
      · rw [← integral_indicator measurableSet_Ioc]; refine integral_congr_ae (Eventually.of_forall
          fun s ↦ ?_); by_cases h2 : q3.1.1 < s ∧ s ≤ q3.2 <;> simp [h1, h2]
      · simp [h1]
    have hdet_eq : (fun q3 ↦ ∫ s, kM (q3, s) * jointAbsCE ℱ P u_hat (q3.1, s) ∂μT) = fun q3 ↦
        if q3.1.1 < q3.2 then detFwd (fun a b ↦ |M a b|) (fun s ↦ mProc ℱ P u_hat (q3.1, s)) q3.2
        else 0 := funext fun q3 ↦ by
      dsimp only [kM]; rw [detFwd_def]; split_ifs with h1
      · rw [← integral_indicator measurableSet_Iic]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only [mProc]; by_cases h3 : s ≤ q3.2 <;> by_cases h2 : q3.1.1 < s <;>
          simp [h1, h2, h3]
      · simp [h1]
    rw [hraw_eq] at h_int h_ce; rw [hdet_eq] at h_ce; exact ⟨h_int, h_ce⟩
  have hbwd_prep : ∀ {M : ℝ → ℝ → ℝ}, IsAdmissibleKernel T M → IsAdmissibleDualKernel T M →
      Integrable (fun q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T ↦
        if q.1.1 < q.2 then (μ[rawBackwardAbs M u_hat | ℱ.progressive]) (q.2, q.1.2)
        else 0) μ3 ∧
      μ3[fun q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T ↦
        if q.1.1 < q.2 then (μ[rawBackwardAbs M u_hat | ℱ.progressive]) (q.2, q.1.2)
        else 0 | m3Space ℱ] =ᵐ[μ3] fun q ↦
        if q.1.1 < q.2 then detBwd (fun a b ↦ |M a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2
        else 0 := fun {M} hM hMd ↦ by
    have hMabs_m := continuous_abs.measurable.comp ((isAdmissibleKernel_iff T M).mp hM).1
    have hrawM := rawBackwardAbs_props hT.le hMd u_hat
    let kM : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T → ℝ :=
      fun q4 ↦ if q4.1.1.1 < q4.1.2 ∧ q4.1.2 ≤ q4.2 then |M q4.2.1 q4.1.2.1| else 0
    have hle2_m4 : MeasurableSet[m4Space ℱ]
        {q4 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T |
          q4.1.2 ≤ q4.2} :=
      measurableSet_le ((@measurable_snd _ _ ℱ.progressive
        Subtype.instMeasurableSpace).comp (@measurable_fst _ _ (m3Space ℱ)
          Subtype.instMeasurableSpace)) (@measurable_snd _ _ (m3Space ℱ)
            Subtype.instMeasurableSpace)
    have hkM_m4 : Measurable[m4Space ℱ] kM := Measurable.ite (hlt1_m4.inter hle2_m4)
      (hMabs_m.comp ((@measurable_snd _ _ (m3Space ℱ) Subtype.instMeasurableSpace).prodMk
        ((@measurable_snd _ _ ℱ.progressive Subtype.instMeasurableSpace).comp
          (@measurable_fst _ _ (m3Space ℱ) Subtype.instMeasurableSpace))))
      (@measurable_const _ _ _ (m4Space ℱ) 0)
    have hkM_lp2 : MemLp kM 2 μ4 :=
      memLp_two_of_slice_sq_le (hkM_m4.mono (m4Space_le ℱ) le_rfl) (C := dualKernelConst T M)
        fun q3 ↦ by
        obtain ⟨hk_int, hk_le⟩ := integrableOn_Ici_dualKernel_sq hMd q3.2
        have hdom : Integrable ((Set.Ici q3.2).indicator
            (fun s : Set.Icc (0 : ℝ) T ↦ (M s.1 q3.2.1) ^ 2)) μT :=
          (integrable_indicator_iff measurableSet_Ici).mpr hk_int
        have hpt : ∀ s : Set.Icc (0 : ℝ) T, (kM (q3, s)) ^ 2 ≤
            (Set.Ici q3.2).indicator (fun s : Set.Icc (0 : ℝ) T ↦ (M s.1 q3.2.1) ^ 2) s :=
          fun s ↦ by
          dsimp only [kM]; split_ifs with h <;>
            [rw [indicator_of_mem (show s ∈ Set.Ici q3.2 from h.2), sq_abs];
             exact (zero_pow two_ne_zero).trans_le (indicator_nonneg (fun _ _ ↦ sq_nonneg _) s)]
        have hs_int : Integrable (fun s ↦ (kM (q3, s)) ^ 2) μT := hdom.mono'
          (((hkM_m4.mono (m4Space_le ℱ) le_rfl).comp
            ((measurable_const (a := q3)).prodMk measurable_id)).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt s))
        exact ⟨hs_int, (integral_mono hs_int hdom hpt).trans
          (by rwa [integral_indicator measurableSet_Ici])⟩
    obtain ⟨_, h_ce⟩ := condExp_m3_kernel_mul_eq u_hat hkM_m4 hkM_lp2
    have hraw_eq : (fun q3 ↦ ∫ s, kM (q3, s) * |progRep u_hat s q3.1.2| ∂μT) = fun q3 ↦
        if q3.1.1 < q3.2 then rawBackwardAbs M u_hat (q3.2, q3.1.2) else 0 := funext fun q3 ↦ by
      dsimp only [kM]; rw [rawBackwardAbs_def, detBwd_def]; split_ifs with h1
      · rw [← integral_indicator measurableSet_Ici]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases h2 : q3.2 ≤ s <;> simp [h1, h2]
      · simp [h1]
    have hdet_eq : (fun q3 ↦ ∫ s, kM (q3, s) * jointAbsCE ℱ P u_hat (q3.1, s) ∂μT) = fun q3 ↦
        if q3.1.1 < q3.2 then detBwd (fun a b ↦ |M a b|) (fun s ↦ mProc ℱ P u_hat (q3.1, s)) q3.2
        else 0 := funext fun q3 ↦ by
      dsimp only [kM]; rw [detBwd_def]; split_ifs with h1
      · rw [← integral_indicator measurableSet_Ici]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only [mProc]; by_cases h2 : q3.2 ≤ s <;> simp [h1, h2, h1.trans_le]
      · simp [h1]
    rw [hraw_eq, hdet_eq] at h_ce
    have hlt_z : MeasurableSet {z : Set.Icc (0 : ℝ) T × (Set.Icc (0 : ℝ) T × Ω) | z.1 < z.2.1} :=
      measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
    have hceB_int : Integrable (fun q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T ↦
        if q.1.1 < q.2 then (μ[rawBackwardAbs M u_hat | ℱ.progressive]) (q.2, q.1.2)
        else 0) μ3 :=
      (he3_mp.integrable_comp_of_integrable (((integrable_condExp :
        Integrable (μ[rawBackwardAbs M u_hat | ℱ.progressive]) μ).comp_snd μT).indicator
        hlt_z)).congr (Eventually.of_forall fun q ↦ by
          change (if (e3 q).1 < (e3 q).2.1 then
            (μ[rawBackwardAbs M u_hat | ℱ.progressive]) (e3 q).2 else 0) = _
          have h1 : (e3 q).1 = q.1.1 := rfl; have h2 : (e3 q).2 = (q.2, q.1.2) := rfl; rw [h1, h2])
    exact ⟨hceB_int, (condExp_tower_backward hrawM.2).trans h_ce⟩
  obtain ⟨hfwdH_int, hfwdH_ce⟩ := hfwd_prep hH
  obtain ⟨hfwdG_int, hfwdG_ce⟩ := hfwd_prep hG
  obtain ⟨hbwdH_int, hbwdH_ce⟩ := hbwd_prep hH hHd
  obtain ⟨hbwdG_int, hbwdG_ce⟩ := hbwd_prep hG hGd
  have hiΦ_u : Integrable (fun q ↦ γ * Φ_u q) μ3 := (hΦ_u_lp2.integrable one_le_two).const_mul γ
  have hiΦ_rhs : Integrable (fun q ↦ Φ_α q + Φ_g q + Φ_run q + (rawFwdH q + K * rawFwdG q) +
      (ceBwdH_q q + K * ceBwdG_q q)) μ3 :=
    (((((hΦ_α_lp2.integrable one_le_two).add (hΦ_g_lp2.integrable one_le_two)).add hΦ_run_int).add
      (hfwdH_int.add (hfwdG_int.const_mul K))).add (hbwdH_int.add (hbwdG_int.const_mul K)))
  have hce_le := condExp_mono (m := m3Space ℱ) hiΦ_u hiΦ_rhs hle_q
  have hΦ_run_ce : μ3[Φ_run | m3Space ℱ] =ᵐ[μ3] Φ_run := EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable (m3Space_le ℱ) hΦ_run_m3.stronglyMeasurable hΦ_run_int)
  have hce_l : μ3[fun q ↦ γ * Φ_u q | m3Space ℱ] =ᵐ[μ3] fun q ↦ γ * mProc ℱ P u_hat q :=
    (condExp_smul γ Φ_u (m3Space ℱ)).trans (hce_u.mono fun _ hq ↦ by
      dsimp only [Pi.smul_apply, smul_eq_mul] at hq ⊢; rw [hq])
  have hce_r : μ3[fun q ↦ Φ_α q + Φ_g q + Φ_run q + (rawFwdH q + K * rawFwdG q) +
        (ceBwdH_q q + K * ceBwdG_q q) | m3Space ℱ] =ᵐ[μ3] fun q ↦
      μ3[Φ_α | m3Space ℱ] q + μ3[Φ_g | m3Space ℱ] q + Φ_run q +
        ((if q.1.1 < q.2 then detFwd (fun a b ↦ |H a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2
          else 0) + K * (if q.1.1 < q.2 then
          detFwd (fun a b ↦ |G a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2 else 0)) +
        ((if q.1.1 < q.2 then detBwd (fun a b ↦ |H a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2
          else 0) + K * (if q.1.1 < q.2 then
          detBwd (fun a b ↦ |G a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2 else 0)) := by
    have hiα : Integrable Φ_α μ3 := hΦ_α_lp2.integrable one_le_two
    have hig : Integrable Φ_g μ3 := hΦ_g_lp2.integrable one_le_two
    have hfH_i : Integrable rawFwdH μ3 := hfwdH_int
    have hfG_i : Integrable rawFwdG μ3 := hfwdG_int
    have hbH_i : Integrable ceBwdH_q μ3 := hbwdH_int
    have hbG_i : Integrable ceBwdG_q μ3 := hbwdG_int
    have hfH_ce' : μ3[rawFwdH | m3Space ℱ] =ᵐ[μ3] fun q ↦
        if q.1.1 < q.2 then detFwd (fun a b ↦ |H a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2
        else 0 := hfwdH_ce
    have hfG_ce' : μ3[rawFwdG | m3Space ℱ] =ᵐ[μ3] fun q ↦
        if q.1.1 < q.2 then detFwd (fun a b ↦ |G a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2
        else 0 := hfwdG_ce
    have hbH_ce' : μ3[ceBwdH_q | m3Space ℱ] =ᵐ[μ3] fun q ↦
        if q.1.1 < q.2 then detBwd (fun a b ↦ |H a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2
        else 0 := hbwdH_ce
    have hbG_ce' : μ3[ceBwdG_q | m3Space ℱ] =ᵐ[μ3] fun q ↦
        if q.1.1 < q.2 then detBwd (fun a b ↦ |G a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2
        else 0 := hbwdG_ce
    filter_upwards [condExp_add (hiα.add hig |>.add hΦ_run_int |>.add
        (hfH_i.add (hfG_i.smul K))) (hbH_i.add (hbG_i.smul K)) (m3Space ℱ),
      condExp_add (hiα.add hig |>.add hΦ_run_int) (hfH_i.add (hfG_i.smul K)) (m3Space ℱ),
      condExp_add (hiα.add hig) hΦ_run_int (m3Space ℱ), condExp_add hiα hig (m3Space ℱ),
      condExp_add hfH_i (hfG_i.smul K) (m3Space ℱ), condExp_smul K rawFwdG (m3Space ℱ),
      condExp_add hbH_i (hbG_i.smul K) (m3Space ℱ), condExp_smul K ceBwdG_q (m3Space ℱ),
      hΦ_run_ce, hfH_ce', hfG_ce', hbH_ce', hbG_ce']
      with q h1 h2 h3 h4 h5 h5s h6 h6s hr hfH hfG hbH hbG
    change μ3[((Φ_α + Φ_g + Φ_run + (rawFwdH + K • rawFwdG)) + (ceBwdH_q + K • ceBwdG_q)) |
        m3Space ℱ] q = _
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h5s h6 h6s
    rw [h1, h2, h3, h4, h5, h5s, h6, h6s, hr, hfH, hfG, hbH, hbG]
  have hle_ce : ∀ᵐ q ∂μ3, γ * mProc ℱ P u_hat q ≤ μ3[Φ_α | m3Space ℱ] q +
      μ3[Φ_g | m3Space ℱ] q + Φ_run q +
      ((if q.1.1 < q.2 then detFwd (fun a b ↦ |H a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2
        else 0) + K * (if q.1.1 < q.2 then
        detFwd (fun a b ↦ |G a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2 else 0)) +
      ((if q.1.1 < q.2 then detBwd (fun a b ↦ |H a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2
        else 0) + K * (if q.1.1 < q.2 then
        detBwd (fun a b ↦ |G a b|) (fun s ↦ mProc ℱ P u_hat (q.1, s)) q.2 else 0)) := by
    filter_upwards [hce_l, hce_le, hce_r] with q hl hle hr; linarith
  have hm_all_m : Measurable (mProc ℱ P u_hat) := Measurable.ite (m3Space_le ℱ _ hS_lt_m3)
    (hU_m.mono (m3Space_le ℱ) le_rfl) measurable_const
  have hm_lp2 : MemLp (mProc ℱ P u_hat) 2 μ3 := hU_lp2.mono' hm_all_m.aestronglyMeasurable
    (Eventually.of_forall fun q ↦ by
      dsimp only [mProc]; rw [Real.norm_eq_abs]; split_ifs <;>
        [exact (abs_of_nonneg (hU_nn q)).le; exact abs_zero.trans_le (hU_nn q)])
  filter_upwards [Measure.ae_ae_of_ae_prod hle_ce, hm_lp2.integrable_sq.prod_right_ae, hα_sl,
    hg_sl] with p hp_ae hm_sq hα_b hg_b
  let m_p : Set.Icc (0 : ℝ) T → ℝ := fun r ↦ mProc ℱ P u_hat (p, r)
  have hm_m : Measurable m_p := hm_all_m.comp ((measurable_const (a := p)).prodMk measurable_id)
  have hm_nn : ∀ r, 0 ≤ m_p r := fun r ↦ by
    dsimp only [m_p, mProc]; split_ifs <;> [exact hU_nn _; rfl]
  have hS_lt_r : MeasurableSet {r : Set.Icc (0 : ℝ) T | p.1 < r} :=
    measurableSet_lt measurable_const measurable_id
  have hite_lt : ∀ {f : Set.Icc (0 : ℝ) T → ℝ} {B : ℝ}, Measurable f → (∀ r, 0 ≤ f r) →
      MemLpTwoLe μT f B → MemLpTwoLe μT (fun r ↦ if p.1 < r then f r else 0) B :=
    fun {f B} hf_m hf_nn hf_b ↦ memLpTwoLe_mono_ae
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) hf_m
        measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        by_cases hr : p.1 < r <;> simp [hr, hf_nn r])
      (memLpTwoLe_ite hS_lt_r hf_b)
  obtain ⟨hfH_m, hfH_b⟩ := detFwd_memLpTwoLe hT.le hH.abs hm_m hm_sq
  obtain ⟨hfG_m, hfG_b⟩ := detFwd_memLpTwoLe hT.le hG.abs hm_m hm_sq
  obtain ⟨hbH_m, hbH_b⟩ :=
    detBwd_memLpTwoLe hT.le (fun _ _ ↦ abs_nonneg _) hH.abs hHd.abs hm_m hm_nn hm_sq
  obtain ⟨hbG_m, hbG_b⟩ :=
    detBwd_memLpTwoLe hT.le (fun _ _ ↦ abs_nonneg _) hG.abs hGd.abs hm_m hm_nn hm_sq
  rw [kernelConst_abs] at hfH_b hbH_b hfG_b hbG_b
  have hfH_it := hite_lt hfH_m (fun r ↦ by
      rw [detFwd_def]; exact integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (hm_nn _))
    (hfH_b : MemLpTwoLe μT (detFwd (fun a b ↦ |H a b|) (fun s ↦ mProc ℱ P u_hat (p, s))) _)
  have hfG_it := hite_lt hfG_m (fun r ↦ by
      rw [detFwd_def]; exact integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (hm_nn _))
    (hfG_b : MemLpTwoLe μT (detFwd (fun a b ↦ |G a b|) (fun s ↦ mProc ℱ P u_hat (p, s))) _)
  have hbH_it := hite_lt hbH_m (fun r ↦ by
      rw [detBwd_def]; exact integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (hm_nn _))
    (hbH_b : MemLpTwoLe μT (detBwd (fun a b ↦ |H a b|) (fun s ↦ mProc ℱ P u_hat (p, s))) _)
  have hbG_it := hite_lt hbG_m (fun r ↦ by
      rw [detBwd_def]; exact integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (hm_nn _))
    (hbG_b : MemLpTwoLe μT (detBwd (fun a b ↦ |G a b|) (fun s ↦ mProc ℱ P u_hat (p, s))) _)
  have hrun_b : MemLpTwoLe μT (fun r ↦ Φ_run (p, r))
      (Real.sqrt T * C_HG * runningNorm u_hat p) := by
    have hcr := memLpTwoLe_const_time (B := C_HG * runningNorm u_hat p) hT.le
      (mul_nonneg hC_nn (runningNorm_nonneg _ _))
    rw [← mul_assoc] at hcr; dsimp only [Φ_run]
    exact hite_lt measurable_const (fun _ ↦ mul_nonneg hC_nn (runningNorm_nonneg _ _)) hcr
  have hα_b' : MemLpTwoLe μT (fun r ↦ μ3[Φ_α | m3Space ℱ] (p, r))
      (Real.sqrt ((μ[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive]) p)) := hα_b
  have hg_b' : MemLpTwoLe μT (fun r ↦ μ3[Φ_g | m3Space ℱ] (p, r))
      (Real.sqrt ((μ[fun p ↦ pathL2Sq hg p.2 | ℱ.progressive]) p)) := hg_b
  have hαg_nn : 0 ≤ Real.sqrt ((μ[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive]) p) +
      Real.sqrt ((μ[fun p ↦ pathL2Sq hg p.2 | ℱ.progressive]) p) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrun_nn : 0 ≤ Real.sqrt T * C_HG * runningNorm u_hat p :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC_nn) (runningNorm_nonneg _ _)
  have hf_nn : 0 ≤ Real.sqrt T * Real.sqrt (kernelConst T H) * Real.sqrt (∫ s, (m_p s) ^ 2 ∂μT) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hg_nn : 0 ≤ Real.sqrt T * Real.sqrt (kernelConst T G) * Real.sqrt (∫ s, (m_p s) ^ 2 ∂μT) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hF_nn : 0 ≤ Real.sqrt T * Real.sqrt (kernelConst T H) * Real.sqrt (∫ s, (m_p s) ^ 2 ∂μT) +
      K * (Real.sqrt T * Real.sqrt (kernelConst T G) * Real.sqrt (∫ s, (m_p s) ^ 2 ∂μT)) :=
    add_nonneg hf_nn (mul_nonneg hK_nn hg_nn)
  have hrhs_b := memLpTwoLe_add (add_nonneg (add_nonneg hαg_nn hrun_nn) hF_nn) hF_nn
    (memLpTwoLe_add (add_nonneg hαg_nn hrun_nn) hF_nn
      (memLpTwoLe_add hαg_nn hrun_nn
        (memLpTwoLe_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hα_b' hg_b') hrun_b)
      (memLpTwoLe_add hf_nn (mul_nonneg hK_nn hg_nn) hfH_it (memLpTwoLe_cmul hK_nn hfG_it)))
    (memLpTwoLe_add hf_nn (mul_nonneg hK_nn hg_nn) hbH_it (memLpTwoLe_cmul hK_nn hbG_it))
  have hleft_b := memLpTwoLe_mono_ae (hm_m.const_mul γ).aestronglyMeasurable
    (hp_ae.mono fun r hr ↦ ⟨mul_nonneg hγ.le (hm_nn r), hr⟩) hrhs_b
  have hleft_eq : Real.sqrt (∫ r, (γ * m_p r) ^ 2 ∂μT) =
      γ * Real.sqrt (∫ r, (m_p r) ^ 2 ∂μT) := by
    simp_rw [mul_pow]; rw [integral_const_mul, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]
  have hmono := hleft_eq ▸ (memLpTwoLe_to_sqrt (by positivity) hleft_b).2
  have hF_eq : Real.sqrt T * Real.sqrt (kernelConst T H) * Real.sqrt (∫ r, (m_p r) ^ 2 ∂μT) +
      K * (Real.sqrt T * Real.sqrt (kernelConst T G) * Real.sqrt (∫ r, (m_p r) ^ 2 ∂μT)) =
      Real.sqrt T * C_HG * Real.sqrt (∫ r, (m_p r) ^ 2 ∂μT) := by
    dsimp only [C_HG]; rw [aprioriForwardConst_def]; ring
  rw [hF_eq] at hmono
  exact (le_inv_mul_iff₀ (sub_pos.mpr h_slip)).mpr (by linarith)

end PointwiseApriori
end Papers.arxiv_2503_04323
