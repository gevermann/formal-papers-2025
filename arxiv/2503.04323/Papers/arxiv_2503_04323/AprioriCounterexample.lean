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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexample to the Unamended Section 9 A Priori Estimate `(9.3)`

Constructs a genuine two-state filtered probability space satisfying right-continuity and
completeness, positive semi-definite kernel `G = 0`, nonnegative strictly sublinear admissible
impact `h(x) = x² / (1 + x²)`, and all slippage hypotheses `(9.1)`–`(9.5)` of Section 9
(`arXiv:2503.04323v1`), showing that unamended `(9.3)` omits `√(C_H^*)` and fails at `ω = false`
with probability `1 / 2` (`\label{a_priori_lemma}`, `\label{est_apriori}`).

Source discrepancies: `arXiv:2503.04323v1` Section 9 (lines 1575–1606, proof line 1673).
-/

public section
namespace Papers.arxiv_2503_04323
open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section UnamendedCounterexample
private noncomputable def ceProb : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private theorem ceProb_false : ceProb {false} = 1 / 2 := by
  simp [ceProb, Measure.dirac_apply' _ (measurableSet_singleton _)]

private theorem ceProb_true : ceProb {true} = 1 / 2 := by
  simp [ceProb, Measure.dirac_apply' _ (measurableSet_singleton _)]

private instance instIsProbabilityMeasureCeProb : IsProbabilityMeasure ceProb := ⟨by
  rw [show (Set.univ : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp,
    measure_union (by simp) (measurableSet_singleton _), ceProb_false, ceProb_true,
    ENNReal.add_halves]⟩

private theorem ceProb_eq_zero_iff (N : Set Bool) : ceProb N = 0 ↔ N = ∅ := by
  refine ⟨fun h0 ↦ Set.ext fun b ↦ ⟨fun hb ↦ ?_, False.elim⟩, fun h ↦ by simp [h]⟩
  have hle : ceProb {b} ≤ 0 := (measure_mono (singleton_subset_iff.mpr hb)).trans_eq h0
  rw [nonpos_iff_eq_zero] at hle
  cases b <;> [rw [ceProb_false] at hle; rw [ceProb_true] at hle] <;> norm_num at hle

private theorem ae_ceProb_iff {Q : Bool → Prop} : (∀ᵐ ω ∂ceProb, Q ω) ↔ ∀ ω, Q ω := by
  rw [ae_iff, ceProb_eq_zero_iff]
  exact ⟨fun h ω ↦ by_contra fun hn ↦ (Set.ext_iff.mp h ω).mp hn, fun h ↦ by ext ω; simp [h ω]⟩

private theorem integral_ceProb (f : Bool → ℝ) : ∫ ω, f ω ∂ceProb = (f false + f true) / 2 := by
  have hsm : StronglyMeasurable f := Measurable.of_discrete.stronglyMeasurable
  rw [ceProb, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)), integral_smul_measure,
    integral_smul_measure, integral_dirac' f false hsm, integral_dirac' f true hsm, smul_eq_mul,
    smul_eq_mul, show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num]; ring

private theorem measSpace_bool_eq_top : (inferInstance : MeasurableSpace Bool) = ⊤ :=
  MeasurableSpace.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ MeasurableSet.of_discrete⟩

private noncomputable def ceFiltration :
    Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool) where
  seq t := if t.1 < 1 / 2 then ⊥ else ⊤
  mono' {s t} hst := by
    dsimp only; split_ifs with hs ht ht
    · exact le_rfl
    · exact bot_le
    · exact False.elim (hs (lt_of_le_of_lt hst ht))
    · exact le_top
  le' _ := measSpace_bool_eq_top ▸ le_top

private theorem ceFiltration_rightContinuous (t : Set.Icc (0 : ℝ) 1) :
    (⨅ s ∈ Set.Ioi t, ceFiltration s) = ceFiltration t := by
  refine le_antisymm ?_ (le_iInf₂ fun _ hs ↦ ceFiltration.mono hs.le)
  change (⨅ s ∈ Set.Ioi t, ceFiltration.seq s) ≤ ceFiltration.seq t
  dsimp only [ceFiltration]; by_cases ht : t.1 < 1 / 2
  · have hm : ((t.1 + 1 / 2) / 2 : ℝ) < 1 / 2 := by linarith
    rw [ite_eq_left ht]
    exact (iInf₂_le ⟨(t.1 + 1 / 2) / 2, ⟨by linarith [t.2.1], by linarith⟩⟩
      (show t.1 < (t.1 + 1 / 2) / 2 by linarith)).trans_eq (ite_eq_left hm)
  · rw [ite_eq_right ht]; exact le_top

private noncomputable def ceImpact (x : ℝ) : ℝ := x ^ 2 / (1 + x ^ 2)

private theorem isAdmissibleImpact_ceImpact : IsAdmissibleImpact ceImpact := by
  have hd : ∀ x : ℝ, HasDerivAt ceImpact (2 * x / (1 + x ^ 2) ^ 2) x := fun x ↦ by
    have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa [sq, two_mul] using ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x))
    refine (hsq.fun_div (hsq.const_add 1) hpos).congr_deriv ?_; field_simp [hpos]; ring
  rw [isAdmissibleImpact_iff, hasBoundedDeriv_iff, hasStrictSublinearGrowth_iff]
  refine ⟨⟨fun x ↦ (hd x).differentiableAt, ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩⟩,
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, fun x ↦ ?_⟩⟩
  · dsimp only; rw [(hd x).deriv, abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 2),
      div_le_one (by positivity), abs_mul, abs_of_pos zero_lt_two]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x, sq_nonneg x]
  · rw [abs_of_nonneg (by rw [ceImpact]; positivity), one_mul]
    linarith [show ceImpact x ≤ 1 by rw [ceImpact, div_le_one (by positivity)]; linarith,
      Real.rpow_nonneg (abs_nonneg x) (1 / 2 : ℝ)]

private def ceZeroKernel : ℝ → ℝ → ℝ := fun _ _ ↦ 0

private theorem isAdmissibleKernel_ceZeroKernel : IsAdmissibleKernel 1 ceZeroKernel :=
  (isAdmissibleKernel_iff 1 _).mpr ⟨measurable_const, 0, fun _ _ ↦ by simp [ceZeroKernel]⟩

private theorem isAdmissibleDualKernel_ceZeroKernel : IsAdmissibleDualKernel 1 ceZeroKernel :=
  (isAdmissibleDualKernel_iff 1 _).mpr ⟨measurable_const, 0, fun _ _ ↦ by simp [ceZeroKernel]⟩

private theorem kernelConst_ceZeroKernel :
    kernelConst 1 ceZeroKernel = 0 ∧ dualKernelConst 1 ceZeroKernel = 0 := by
  have himg : ∀ f : ℝ → ℝ, (∀ t, f t = 0) → (f '' Set.Icc (0 : ℝ) 1) = {0} := fun f hf ↦
    Set.ext fun y ↦ ⟨fun ⟨t, _, h⟩ ↦ h.symm.trans (hf t),
      fun h ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, (hf 0).trans h.symm⟩⟩
  rw [kernelConst_def, dualKernelConst_def, himg _ (fun _ ↦ by simp [ceZeroKernel]),
    himg _ (fun _ ↦ by simp [ceZeroKernel]), csSup_singleton]; exact ⟨rfl, rfl⟩

private theorem kernelConst_penaltyKernel_ce : kernelConst 1 (penaltyKernel 1 0 1) = 1 := by
  rw [kernelConst_def]
  have hslice : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ s in Set.Icc 0 t, |penaltyKernel 1 0 1 t s| ^ 2) = t := fun t ht ↦ by
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
      rw [ae_iff, show {s : ℝ | ¬ s ≠ t} = {t} by ext; simp, measure_singleton]
    have hae : (fun s : ℝ ↦ |penaltyKernel 1 0 1 t s| ^ 2) =ᵐ[volume.restrict (Set.Icc 0 t)]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with s hs hst
      simp [penaltyKernel_apply, lt_of_le_of_ne hst.2 hs]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht.1]
  exact le_antisymm (csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) (by
      rintro _ ⟨t, ht, rfl⟩; exact (hslice t ht).trans_le ht.2))
    (le_csSup (bddAbove_kernelConst_set (isAdmissibleKernel_penaltyKernel 1 0 1))
      ⟨1, ⟨zero_le_one, le_rfl⟩, hslice 1 ⟨zero_le_one, le_rfl⟩⟩)

private noncomputable def ceRawStep (c₀ c₁ c₂ : ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Bool) : ℝ :=
  if t.1 < 1 / 2 then c₀ else if ω = false then c₁ else c₂

private theorem isProgressive_ceRawStep (c₀ c₁ c₂ : ℝ) :
    MeasureTheory.IsProgressive ceFiltration (ceRawStep c₀ c₁ c₂) := fun t₀ ↦ by
  by_cases ht₀ : t₀.1 < 1 / 2
  · rw [show (fun p : Set.Iic t₀ × Bool ↦ ceRawStep c₀ c₁ c₂ p.1.1 p.2) = fun _ ↦ c₀ from
      funext fun p ↦ ite_eq_left (lt_of_le_of_lt p.1.2 ht₀)]
    exact measurable_const
  · rw [show ceFiltration.seq t₀ = ⊤ from ite_eq_right ht₀]
    exact Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp
        (measurable_subtype_coe.comp measurable_fst)) measurable_const) measurable_const
      (Measurable.ite (@measurable_snd (Set.Iic t₀) Bool Subtype.instMeasurableSpace ⊤
        {false} trivial) measurable_const measurable_const)

private noncomputable def ceStep (c₀ c₁ c₂ : ℝ) : ProgL2 ceFiltration ceProb :=
  mkProgL2 (ceRawStep c₀ c₁ c₂) (isProgressive_ceRawStep c₀ c₁ c₂) (by
    have hm :=
      ((ceFiltration.measurable_progressive_iff (f := Function.uncurry (ceRawStep c₀ c₁ c₂))).mpr
        (isProgressive_ceRawStep c₀ c₁ c₂)).mono (progressive_le_prod ceFiltration) le_rfl
    refine (memLp_const (μ := ambMeasure 1 ceProb) (max |c₀| (max |c₁| |c₂|))).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, ceRawStep]; rw [Real.norm_eq_abs]; split_ifs
    · exact le_max_left _ _
    · exact (le_max_left |c₁| |c₂|).trans (le_max_right _ _)
    · exact (le_max_right |c₁| |c₂|).trans (le_max_right _ _))

private theorem ceStep_coeFn (c₀ c₁ c₂ : ℝ) :
    (ceStep c₀ c₁ c₂ : Set.Icc (0 : ℝ) 1 × Bool → ℝ) =ᵐ[ambMeasure 1 ceProb]
      Function.uncurry (ceRawStep c₀ c₁ c₂) := mkProgL2_coeFn _ _ _

private theorem ceStep_add (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ceStep a₀ a₁ a₂ + ceStep b₀ b₁ b₂ = ceStep (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  let μ := ambMeasure 1 ceProb; rw [progL2_ext_ae]
  filter_upwards [Lp.coeFn_add (ceStep a₀ a₁ a₂ : Lp ℝ 2 μ) (ceStep b₀ b₁ b₂ : Lp ℝ 2 μ),
    ceStep_coeFn a₀ a₁ a₂, ceStep_coeFn b₀ b₁ b₂,
    ceStep_coeFn (a₀ + b₀) (a₁ + b₁) (a₂ + b₂)] with p hp ha hb hab
  change ((ceStep a₀ a₁ a₂ : Lp ℝ 2 μ) + (ceStep b₀ b₁ b₂ : Lp ℝ 2 μ) : Lp ℝ 2 μ) p = _
  rw [hp, Pi.add_apply, ha, hb, hab]; dsimp only [Function.uncurry, ceRawStep]; split_ifs <;> rfl

private theorem ceStep_smul (r a₀ a₁ a₂ : ℝ) :
    r • ceStep a₀ a₁ a₂ = ceStep (r * a₀) (r * a₁) (r * a₂) := by
  let μ := ambMeasure 1 ceProb; rw [progL2_ext_ae]
  filter_upwards [Lp.coeFn_smul r (ceStep a₀ a₁ a₂ : Lp ℝ 2 μ),
    ceStep_coeFn a₀ a₁ a₂, ceStep_coeFn (r * a₀) (r * a₁) (r * a₂)] with p hp ha hra
  change (r • (ceStep a₀ a₁ a₂ : Lp ℝ 2 μ) : Lp ℝ 2 μ) p = _
  rw [hp, Pi.smul_apply, smul_eq_mul, ha, hra]
  dsimp only [Function.uncurry, ceRawStep]; split_ifs <;> rfl

private theorem ceStep_sub (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ceStep a₀ a₁ a₂ - ceStep b₀ b₁ b₂ = ceStep (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (ceStep b₀ b₁ b₂), ceStep_smul, ceStep_add]
  congr 1 <;> ring

private theorem integral_ceRawStep (a₀ a₁ a₂ : ℝ) (ω : Bool) :
    ∫ t : Set.Icc (0 : ℝ) 1, ceRawStep a₀ a₁ a₂ t ω ∂(timeMeasure 1) =
      (a₀ + if ω = false then a₁ else a₂) / 2 := by
  let aω : ℝ := if ω = false then a₁ else a₂
  change ∫ t : Set.Icc (0 : ℝ) 1, (if t.1 < 1 / 2 then a₀ else aω) ∂(timeMeasure 1) = (a₀ + aω) / 2
  rw [integral_timeMeasure 1 (fun t : ℝ ↦ if t < 1 / 2 then a₀ else aω)]
  have heq1 : EqOn (fun t : ℝ ↦ if t < 1 / 2 then a₀ else aω) (fun _ ↦ a₀) (Set.Ico 0 (1 / 2)) :=
    fun _ ht ↦ ite_eq_left ht.2
  have heq2 : EqOn (fun t : ℝ ↦ if t < 1 / 2 then a₀ else aω) (fun _ ↦ aω) (Set.Icc (1 / 2) 1) :=
    fun _ ht ↦ ite_eq_right ht.1.not_gt
  rw [← Set.Ico_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
    setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ico _ _) (h2 : _ ∈ Set.Icc _ _) ↦
      h1.2.not_ge h2.1) measurableSet_Icc
      ((integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun heq1.symm measurableSet_Ico)
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).congr_fun heq2.symm measurableSet_Icc),
    setIntegral_congr_fun measurableSet_Ico heq1, setIntegral_congr_fun measurableSet_Icc heq2,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, measureReal_def,
    measureReal_def, Real.volume_Ico, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; ring

private theorem ceStep_ae_slice (c₀ c₁ c₂ : ℝ) (ω : Bool) :
    ∀ᵐ t ∂(timeMeasure 1), (ceStep c₀ c₁ c₂ : _ → ℝ) (t, ω) =
      Function.uncurry (ceRawStep c₀ c₁ c₂) (t, ω) := by
  have h1 : (ceStep c₀ c₁ c₂ : _ → ℝ) =ᵐ[(timeMeasure 1).prod ceProb]
      Function.uncurry (ceRawStep c₀ c₁ c₂) := ae_amb_iff.mp (ceStep_coeFn c₀ c₁ c₂)
  exact ae_ceProb_iff.mp (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)) ω

private theorem pathL2Sq_ceStep_false (c₀ c₁ c₂ : ℝ) :
    pathL2Sq (ceStep c₀ c₁ c₂) false = (c₀ ^ 2 + c₁ ^ 2) / 2 := by
  rw [pathL2Sq_def, show (∫ t, ((ceStep c₀ c₁ c₂ : _ → ℝ) (t, false)) ^ 2 ∂(timeMeasure 1)) =
      ∫ t, ceRawStep (c₀ ^ 2) (c₁ ^ 2) (c₂ ^ 2) t false ∂(timeMeasure 1) from
    integral_congr_ae ((ceStep_ae_slice c₀ c₁ c₂ false).mono fun _ ht ↦ by
      dsimp only; rw [ht]; dsimp only [Function.uncurry, ceRawStep]; split_ifs <;> rfl),
    integral_ceRawStep]; simp

private theorem progCondExpL2_liftOmegaL2_ce (Z : Lp ℝ 2 ceProb) (z₁ z₂ : ℝ)
    (hZ : ∀ ω : Bool, (Z : Bool → ℝ) ω = if ω = false then z₁ else z₂) :
    progCondExpL2 ceFiltration ceProb (liftOmegaL2 1 ceProb Z) =
      ceStep ((z₁ + z₂) / 2) z₁ z₂ := by
  rw [progL2_ext_ae]
  have hfst : ∀ᵐ t ∂(timeMeasure 1), ∀ ω : Bool, (progCondExpL2 ceFiltration ceProb
      (liftOmegaL2 1 ceProb Z) : Set.Icc (0 : ℝ) 1 × Bool → ℝ) (t, ω) =
      ceRawStep ((z₁ + z₂) / 2) z₁ z₂ t ω := by
    filter_upwards [ae_time_progCondExpL2_liftOmegaL2_ae_eq_condExp ceFiltration ceProb Z] with t ht
    intro ω; have hω := ae_ceProb_iff.mp ht ω; dsimp only at hω; rw [hω]; dsimp only [ceRawStep]
    by_cases hlt : t.1 < 1 / 2
    · rw [ite_eq_left hlt, show ceFiltration t = ⊥ from ite_eq_left hlt,
        congr_fun (condExp_bot (μ := ceProb) (Z : Bool → ℝ)) ω, integral_ceProb,
        hZ false, hZ true]; simp
    · rw [ite_eq_right hlt, show ceFiltration t = (inferInstance : MeasurableSpace Bool) from
          (ite_eq_right hlt).trans measSpace_bool_eq_top.symm,
        congr_fun (condExp_of_stronglyMeasurable le_rfl (Lp.stronglyMeasurable Z)
          ((Lp.memLp Z).integrable one_le_two)) ω, hZ ω]
  have hpre : (progCondExpL2 ceFiltration ceProb (liftOmegaL2 1 ceProb Z) :
      Set.Icc (0 : ℝ) 1 × Bool → ℝ) =ᵐ[ambMeasure 1 ceProb]
      Function.uncurry (ceRawStep ((z₁ + z₂) / 2) z₁ z₂) :=
    ae_amb_iff.mpr ((Measure.quasiMeasurePreserving_fst (μ := timeMeasure 1) (ν := ceProb)).ae
      hfst |>.mono fun p hp ↦ hp p.2)
  exact hpre.trans (ceStep_coeFn ((z₁ + z₂) / 2) z₁ z₂).symm

/-- Genuine filtered probability space counterexample (`T = 1`, `Ω = Bool`, uniform probability
measure `P` with `P {false} = P {true} = 1 / 2`, right-continuous and `P`-complete filtration `ℱ`,
`X₀ = 1`, `γ = 3`, `φ = 0`, `ϱ = 1`, `G = 0`, `g = 0`, smooth nonnegative strictly sublinear
admissible impact `h(x) = x² / (1 + x²)`) satisfying all standing assumptions and the unamended
Section 9 slippage condition `(9.1)` on which the unique optimal strategy `u_hat` and nonlinear
Fredholm solution has `‖u_hat(false)‖_{L²([0, 1])} = 5 / 7 > 0` while the unamended right-hand
side of `(9.3)` evaluates to `0` at `ω = false` (`\label{a_priori_lemma}`, `\label{est_apriori}`).
-/
theorem counterexample_unamended_apriori_lemma :
    ∃ (P : Measure Bool) (hP : IsProbabilityMeasure P)
      (ℱ : Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool))
      (G : ℝ → ℝ → ℝ) (hG : IsAdmissibleKernel 1 G)
      (h : ℝ → ℝ) (hh : IsAdmissibleImpact h)
      (S g u_hat : ProgL2 ℱ P) (S_T : Lp ℝ 2 P),
      IsAdmissibleDualKernel 1 G ∧
      let α := alphaSignal ℱ P S S_T
      let α_tilde := @effectiveSignal _ _ _ ℱ P ⟨hP.measure_univ ▸ ENNReal.one_lt_top⟩ 1 0 1 α
      let C_H := kernelConst 1 (penaltyKernel 1 0 1)
      let C_G := kernelConst 1 G
      let C_Gd := dualKernelConst 1 G
      let C_HG := aprioriForwardConst 1 0 1 G h
      let C_gamma_unamended :=
        (3 : ℝ) - Real.sqrt 1 * (2 * Real.sqrt C_H +
          derivSupNorm h * (Real.sqrt C_G +
            Real.sqrt (1 * C_Gd) * (3 - 2 * Real.sqrt 1 * C_HG)⁻¹ * C_HG))
      let unamended_rhs : Bool → ℝ := fun ω ↦
        (C_gamma_unamended)⁻¹ *
          (pathL2Norm α_tilde ω + pathL2Norm (compProgL2 ℱ P hh.hasLinearGrowth g) ω +
            derivSupNorm h * Real.sqrt C_Gd * (3 - 2 * Real.sqrt 1 * C_HG)⁻¹ *
              (Real.sqrt (∫ t : Set.Icc (0 : ℝ) 1,
                  progCondExpL1 ℱ P (fun p ↦ pathL2Sq α_tilde p.2) (t, ω) ∂(timeMeasure 1)) +
                Real.sqrt (∫ t : Set.Icc (0 : ℝ) 1,
                  progCondExpL1 ℱ P (fun p ↦ pathL2Sq (compProgL2 ℱ P hh.hasLinearGrowth g) p.2)
                    (t, ω) ∂(timeMeasure 1))))
      (∀ t : Set.Icc (0 : ℝ) 1, (⨅ s ∈ Set.Ioi t, ℱ s) = ℱ t) ∧
      (∀ N : Set Bool, P N = 0 → MeasurableSet[ℱ ⟨0, ⟨le_rfl, zero_le_one⟩⟩] N) ∧
      IsPosSemidefKernel ℱ P hG ∧ (∀ x : ℝ, 0 ≤ h x) ∧
      IsMonotoneOp ℱ P hG hh.hasBoundedDeriv g ∧
      2 * Real.sqrt 1 * max C_HG (Real.sqrt C_H + (1 / 2) * derivSupNorm h *
        (Real.sqrt C_G + Real.sqrt (1 * C_Gd) * (3 - 2 * Real.sqrt 1 * C_HG)⁻¹ * C_HG)) < 3 ∧
      0 < C_gamma_unamended ∧
      IsOptimalStrategy ℱ P zero_le_one 1 3 0 1 hG hh.hasLinearGrowth α g S_T u_hat ∧
      IsFredholmSolution ℱ P 1 3 0 1 hG hh.hasBoundedDeriv α g u_hat ∧
      P {false} = 1 / 2 ∧ pathL2Norm u_hat false = 5 / 7 ∧
      unamended_rhs false = 0 ∧ ¬ (∀ᵐ ω ∂P, pathL2Norm u_hat ω ≤ unamended_rhs ω) := by
  let S : ProgL2 ceFiltration ceProb := ceStep 0 (-48) 0
  let u_hat : ProgL2 ceFiltration ceProb := ceStep (-1) (1 / 7) (97 / 7)
  let μ := ambMeasure 1 ceProb
  let ceST : Lp ℝ 2 ceProb := ((memLp_const (μ := ceProb) (49 : ℝ)).mono'
    Measurable.of_discrete.aestronglyMeasurable
    (Eventually.of_forall fun ω : Bool ↦ by cases ω <;> norm_num)).toLp
    (fun ω : Bool ↦ if ω = false then (-47 : ℝ) else 49)
  have hST_app : ∀ ω : Bool, (ceST : Bool → ℝ) ω = if ω = false then -47 else 49 :=
    ae_ceProb_iff.mp (((memLp_const (μ := ceProb) (49 : ℝ)).mono'
      Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun b : Bool ↦ by cases b <;> norm_num)).coeFn_toLp)
  have hvol0 : volterraOp ceFiltration ceProb isAdmissibleKernel_ceZeroKernel = 0 := by
    ext1 u; rw [zero_apply, ← norm_le_zero_iff]
    have hb := norm_volterraOp_le ceFiltration ceProb zero_le_one isAdmissibleKernel_ceZeroKernel u
    rwa [kernelConst_ceZeroKernel.1, mul_zero, Real.sqrt_zero, zero_mul] at hb
  have hcomp0 :
      compProgL2 ceFiltration ceProb isAdmissibleImpact_ceImpact.hasLinearGrowth 0 = 0 := by
    rw [progL2_ext_ae]
    filter_upwards [compProgL2_coeFn ceFiltration ceProb
      isAdmissibleImpact_ceImpact.hasLinearGrowth 0, Lp.coeFn_zero ℝ 2 μ] with p hp1 hp0
    change (compProgL2 ceFiltration ceProb _ 0 : Lp ℝ 2 μ) p = (0 : Lp ℝ 2 μ) p
    rw [hp1, show ((0 : ProgL2 ceFiltration ceProb) : Lp ℝ 2 μ) = 0 from rfl, hp0]; simp [ceImpact]
  have hnl0 : ∀ u, nonlinearOp ceFiltration ceProb isAdmissibleKernel_ceZeroKernel
      isAdmissibleImpact_ceImpact.hasBoundedDeriv 0 u = 0 := fun u ↦ by
    rw [nonlinearOp_def, distortionProcess_def, volterraAdjoint_def, hvol0, map_zero, zero_apply,
      zero_apply, add_zero, add_zero, hcomp0]
  have hα_tilde : effectiveSignal ceFiltration ceProb 1 0 1
      (alphaSignal ceFiltration ceProb S ceST) = ceStep 0 0 48 := by
    have hdr : penaltyDrift ceFiltration ceProb 1 0 1 = ceStep 1 1 1 := by
      rw [progL2_ext_ae]
      filter_upwards [penaltyDrift_coeFn ceFiltration ceProb 1 0 1, ceStep_coeFn 1 1 1]
        with p hp hs
      change (penaltyDrift ceFiltration ceProb 1 0 1 : Lp ℝ 2 μ) p = (ceStep 1 1 1 : Lp ℝ 2 μ) p
      rw [hp, hs]; dsimp only [Function.uncurry, ceRawStep]; split_ifs <;> ring
    rw [effectiveSignal_def, alphaSignal_def, progCondExpL2_liftOmegaL2_ce ceST (-47) 49 hST_app,
      hdr, ceStep_sub, ceStep_sub]; congr 1 <;> norm_num
  have hpen_u : volterraOp ceFiltration ceProb (isAdmissibleKernel_penaltyKernel 1 0 1) u_hat +
      volterraAdjoint ceFiltration ceProb (isAdmissibleKernel_penaltyKernel 1 0 1) u_hat =
      ceStep 3 (-3 / 7) (45 / 7) := by
    have hsp := softPenalty_adjoint_eq_penaltyKernel ceFiltration ceProb zero_le_one 0 0 1 u_hat
    have hdr0 : penaltyDrift ceFiltration ceProb 0 0 1 = 0 := progL2_ext_ae.mpr
      ((penaltyDrift_coeFn ceFiltration ceProb 0 0 1).trans ((Lp.coeFn_zero ℝ 2 μ).symm.mono
        fun _ hp ↦ (zero_mul _).trans hp))
    have hlp0 : Lp.const 2 ceProb (0 : ℝ) = 0 :=
      Lp.ext_iff.mpr ((Lp.coeFn_const 2 ceProb (0 : ℝ)).trans (Lp.coeFn_zero ℝ 2 ceProb).symm)
    let tMax : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    rw [zero_smul, one_smul, zero_add, hdr0, zero_add, terminalInventory_def, inventoryAt_def,
      hlp0, zero_add] at hsp; rw [← hsp]
    have hchg : ∀ ω : Bool, (inventoryChangeAt ceFiltration ceProb tMax u_hat : Bool → ℝ) ω =
        if ω = false then -3 / 7 else 45 / 7 := fun ω ↦ by
      rw [ae_ceProb_iff.mp (inventoryChangeAt_coeFn ceFiltration ceProb tMax u_hat) ω]; dsimp only
      have hae : ∀ᵐ s ∂(timeMeasure 1), (u_hat : _ → ℝ) (s, ω) =
          ceRawStep (-1) (1 / 7) (97 / 7) s ω := ceStep_ae_slice (-1) (1 / 7) (97 / 7) ω
      rw [show (Set.Iic tMax : Set (Set.Icc (0 : ℝ) 1)) = Set.univ from
        Set.ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ s.2.2⟩, Measure.restrict_univ,
        integral_congr_ae hae, integral_ceRawStep]
      cases ω <;> norm_num
    rw [progCondExpL2_liftOmegaL2_ce _ (-3 / 7) (45 / 7) hchg]; congr 1; norm_num
  have hfred : IsFredholmSolution ceFiltration ceProb 1 3 0 1 isAdmissibleKernel_ceZeroKernel
      isAdmissibleImpact_ceImpact.hasBoundedDeriv (alphaSignal ceFiltration ceProb S ceST) 0
      u_hat := by
    rw [isFredholmSolution_iff, hnl0, add_zero, add_assoc, hpen_u, hα_tilde]
    dsimp only [u_hat]; rw [ceStep_smul, ceStep_add]; congr 1 <;> norm_num
  have hopt := ((existsUnique_optimalStrategy_mainNonlinear ceFiltration ceProb zero_le_one 1
    (by norm_num : (0 : ℝ) < 3) le_rfl zero_le_one isAdmissibleKernel_ceZeroKernel
    isAdmissibleImpact_ceImpact (alphaSignal ceFiltration ceProb S ceST) 0 ceST
    ((isMonotoneOp_iff _ _ _ _ _).mpr fun _ _ ↦ by simp [hnl0])).2.2 u_hat).mpr hfred
  have hnorm_u : pathL2Norm u_hat false = 5 / 7 := by
    rw [pathL2Norm_eq_sqrt, show u_hat = ceStep (-1) (1 / 7) (97 / 7) from rfl,
      pathL2Sq_ceStep_false, show ((-1 : ℝ) ^ 2 + (1 / 7) ^ 2) / 2 = (5 / 7) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hnorm_α : pathL2Norm (effectiveSignal ceFiltration ceProb 1 0 1
      (alphaSignal ceFiltration ceProb S ceST)) false = 0 := by
    rw [pathL2Norm_eq_sqrt, hα_tilde, pathL2Sq_ceStep_false]; norm_num
  have hnorm_g : pathL2Norm (compProgL2 ceFiltration ceProb
      isAdmissibleImpact_ceImpact.hasLinearGrowth 0) false = 0 := by
    rw [pathL2Norm_eq_sqrt, hcomp0,
      show (0 : ProgL2 ceFiltration ceProb) = ceStep 0 0 0 from
        (zero_smul ℝ (ceStep 0 0 0)).symm.trans
          (by simpa only [mul_zero] using ceStep_smul 0 0 0 0),
      pathL2Sq_ceStep_false]; norm_num
  refine ⟨ceProb, inferInstance, ceFiltration, ceZeroKernel, isAdmissibleKernel_ceZeroKernel,
    ceImpact, isAdmissibleImpact_ceImpact, S, 0, u_hat, ceST,
    isAdmissibleDualKernel_ceZeroKernel, ?_⟩
  dsimp only
  rw [aprioriForwardConst_def, kernelConst_penaltyKernel_ce, kernelConst_ceZeroKernel.1,
    kernelConst_ceZeroKernel.2]
  refine ⟨ceFiltration_rightContinuous, fun N hN ↦ by
      rw [(ceProb_eq_zero_iff N).mp hN]
      exact @MeasurableSet.empty Bool (ceFiltration ⟨0, ⟨le_rfl, zero_le_one⟩⟩),
    (isPosSemidefKernel_iff _ _ _).mpr fun u ↦ by rw [hvol0, zero_apply, inner_zero_right],
    fun x ↦ by rw [ceImpact]; positivity,
    (isMonotoneOp_iff _ _ _ _ _).mpr fun _ _ ↦ by simp [hnl0],
    by norm_num, by norm_num, hopt, hfred, ceProb_false, hnorm_u,
    by rw [hnorm_α, hnorm_g]; norm_num, fun hae ↦ ?_⟩
  have hfalse := ae_ceProb_iff.mp hae false
  rw [hnorm_α, hnorm_g, hnorm_u] at hfalse; norm_num at hfalse
end UnamendedCounterexample
end Papers.arxiv_2503_04323
