module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16039.MeanFieldDynamics
public import Papers.arxiv_2503_16039.MeyerMarket

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Uniform Positivity and Meyer Measurability for Admissible Mean-Field Wealth

Section 3.1 (`Proposition 3.3`, `main.tex` L790–799) of
arXiv:2503.16039v4 (Bank & Sedrakjan):

* `mfWealth_pos_of_admissible`: for any admissible representative strategy
  `φ_hat ∈ \bar{\mathcal{A}}` under `IsAdmissibleMFTypeDist`, `mfWealth` is `𝕋.prod P`-almost
  surely uniformly bounded away from zero on `[0, T_hor]`, the realized strategy is
  `meyerSigmaField`-measurable, and jump returns remain uniformly bounded away from zero by
  `c_jmp > 0` at every Poisson jump mark.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

open scoped Papers.arxiv_2503_16039

private lemma ae_continuous_stochasticExp_lift_of_bound {T Ω : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {goodT : Set T} (hgood_null : 𝕋 goodTᶜ = 0)
    {H : ℝ≥0 → T × Ω → ℝ} (hH_meas : ∀ p : T × Ω, Measurable (fun s ↦ H s p))
    {K : ℝ} (hHb : ∀ t₀ ∈ goodT, ∀ s ω, |H s (t₀, ω)| ≤ K) :
    ∀ᵐ p ∂(𝕋.prod P),
      Continuous (fun t ↦
        (mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW).stochasticExp H t p) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hW_lift := mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW
  have hcW_lift : ∀ᵐ p ∂(𝕋.prod P), Continuous (fun t ↦ mfLiftProcess T W t p) :=
    ((measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.ae hcW).mono fun _ h ↦ by
      simpa only [mfLiftProcess_apply] using h
  by_cases hLBI : LocallyBrownianIntegrable (mfFullFiltration mT ℱ) (𝕋.prod P) H
  · exact hW_lift.ae_continuous_stochasticExp hcW_lift hLBI
  · have hI0 : hW_lift.localItoIntegral H = 0 := by
      classical
      rw [IsFilteredPreBrownianReal.localItoIntegral_def]
      split_ifs with h
      · exact absurd h.2 hLBI
      · rfl
    have hgood_prod : ∀ᵐ p : T × Ω ∂(𝕋.prod P), p.1 ∈ goodT := by
      have hnull_prod : (𝕋.prod P) (goodTᶜ ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, hgood_null, zero_mul]
      exact Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull_prod) fun p hp ↦
        by_contra fun hn ↦ hp ⟨hn, trivial⟩
    refine hgood_prod.mono fun p hp ↦ ?_
    have hint (T' : ℝ≥0) : IntegrableOn (fun s ↦ (H s p) ^ 2) (Set.Ioc 0 T') nnvolume := by
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T')) :=
        isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc, tsub_zero]; exact ENNReal.coe_ne_top)
      refine Integrable.of_bound
        (((hH_meas p).pow_const 2).stronglyMeasurable.aestronglyMeasurable) (K ^ 2)
        (.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hHb p.1 hp s p.2) 2
    have hQ_cont : Continuous (fun t ↦ itoQuadVar H t p) := by
      simp_rw [itoQuadVar_apply]
      exact continuous_integral_Ioc_of_forall_integrable hint
    have h_eq : (fun t ↦ hW_lift.stochasticExp H t p) =
        fun t ↦ Real.exp (0 - (1 / 2 : ℝ) * itoQuadVar H t p) := by
      ext t; simp [IsFilteredPreBrownianReal.stochasticExp_apply, hI0]
    rw [h_eq]
    exact Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul hQ_cont))

private lemma exists_pos_lower_bound_of_continuous_pos {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (hpos : ∀ t, 0 < f t) (T_hor : ℝ≥0) : ∃ c : ℝ, 0 < c ∧ ∀ t ≤ T_hor, c ≤ f t := by
  obtain ⟨t_min, _, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ≥0), le_rfl, zero_le⟩ hf.continuousOn
  exact ⟨f t_min, hpos t_min, fun t ht ↦ ht_min ⟨zero_le, ht⟩⟩

private lemma integrable_of_isIntegerValued_of_isFiniteMeasure {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] {μ : Measure α} (hInt : μ.IsIntegerValued) [IsFiniteMeasure μ]
    (f : α → ℝ) : Integrable f μ := by
  classical
  obtain ⟨x, hx⟩ := hInt.exists_eq_sum_dirac
  have hsum_fin : (∑' n : ℕ, ((x n).elim 0 Measure.dirac : Measure α) Set.univ) ≠ ∞ := by
    have hu := congrArg (fun m : Measure α ↦ m Set.univ) hx
    rw [Measure.sum_apply _ MeasurableSet.univ] at hu
    exact hu ▸ measure_ne_top μ Set.univ
  have hs : {n : ℕ | (x n).isSome}.Finite :=
    (ENNReal.finite_const_le_of_tsum_ne_top hsum_fin one_ne_zero).subset fun n hn ↦ by
      cases hxn : x n with
      | none => simp [hxn] at hn
      | some a => simp [hxn]
  have hsum_apply (F : Finset ℕ) (m : ℕ → Measure α) (A : Set α) :
      (∑ n ∈ F, m n) A = ∑ n ∈ F, m n A := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hμ_eq : μ = ∑ n ∈ hs.toFinset, ((x n).elim 0 Measure.dirac : Measure α) := by
    ext A hA
    rw [hx, Measure.sum_apply _ hA, hsum_apply]
    refine tsum_eq_sum fun n hn ↦ ?_
    have hnone : x n = none := by
      by_contra hne
      exact hn (hs.mem_toFinset.mpr (Option.isSome_iff_ne_none.mpr hne))
    simp [hnone]
  rw [hμ_eq]
  induction hs.toFinset using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert n s hns ih =>
    rw [Finset.sum_insert hns]
    refine Integrable.add_measure ?_ ih
    cases x n with
    | none => exact integrable_zero_measure
    | some q => exact integrable_dirac (by simp)

private def mfGoodMark {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) : Set (T × E) :=
  {q : T × E |
    ((τ q.1).ζ q.2 = 0 → (τ q.1).η q.2 = 0 ∨
      (mfEtaUnder ν τ hη hζ q.1 0 ≤ ((τ q.1).η q.2 : EReal) ∧
        ((τ q.1).η q.2 : EReal) ≤ mfEtaOver ν τ hη hζ q.1 0)) ∧
    ((τ q.1).ζ q.2 ≠ 0 →
      mfEtaUnder ν τ hη hζ q.1 ((τ q.1).ζ q.2) ≤ ((τ q.1).η q.2 : EReal) ∧
        ((τ q.1).η q.2 : EReal) ≤ mfEtaOver ν τ hη hζ q.1 ((τ q.1).ζ q.2))}

private lemma measurableSet_mfGoodMark {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) :
    MeasurableSet (mfGoodMark ν τ hη hζ) := by
  have hηE : Measurable (fun q : T × E ↦ ((τ q.1).η q.2 : EReal)) :=
    measurable_coe_real_ereal.comp hη
  have hU0 : Measurable (fun q : T × E ↦ mfEtaUnder ν τ hη hζ q.1 0) :=
    (measurable_mfEtaUnder ν τ hη hζ 0).comp measurable_fst
  have hO0 : Measurable (fun q : T × E ↦ mfEtaOver ν τ hη hζ q.1 0) :=
    (measurable_mfEtaOver ν τ hη hζ 0).comp measurable_fst
  have hUz : Measurable (fun q : T × E ↦ mfEtaUnder ν τ hη hζ q.1 ((τ q.1).ζ q.2)) :=
    (measurable_uncurry_mfEtaUnder ν τ hη hζ).comp (measurable_fst.prodMk hζ)
  have hOz : Measurable (fun q : T × E ↦ mfEtaOver ν τ hη hζ q.1 ((τ q.1).ζ q.2)) :=
    (measurable_uncurry_mfEtaOver ν τ hη hζ).comp (measurable_fst.prodMk hζ)
  have hζ0 : MeasurableSet {q : T × E | (τ q.1).ζ q.2 = 0} := hζ (measurableSet_singleton 0)
  have hη0 : MeasurableSet {q : T × E | (τ q.1).η q.2 = 0} := hη (measurableSet_singleton 0)
  have hB0 : MeasurableSet {q : T × E | mfEtaUnder ν τ hη hζ q.1 0 ≤ ((τ q.1).η q.2 : EReal) ∧
      ((τ q.1).η q.2 : EReal) ≤ mfEtaOver ν τ hη hζ q.1 0} :=
    (measurableSet_le hU0 hηE).inter (measurableSet_le hηE hO0)
  have hBz : MeasurableSet {q : T × E |
      mfEtaUnder ν τ hη hζ q.1 ((τ q.1).ζ q.2) ≤ ((τ q.1).η q.2 : EReal) ∧
      ((τ q.1).η q.2 : EReal) ≤ mfEtaOver ν τ hη hζ q.1 ((τ q.1).ζ q.2)} :=
    (measurableSet_le hUz hηE).inter (measurableSet_le hηE hOz)
  have heq : mfGoodMark ν τ hη hζ =
      ({q : T × E | (τ q.1).ζ q.2 = 0}ᶜ ∪ ({q : T × E | (τ q.1).η q.2 = 0} ∪
        {q : T × E | mfEtaUnder ν τ hη hζ q.1 0 ≤ ((τ q.1).η q.2 : EReal) ∧
          ((τ q.1).η q.2 : EReal) ≤ mfEtaOver ν τ hη hζ q.1 0})) ∩
      ({q : T × E | (τ q.1).ζ q.2 = 0} ∪
        {q : T × E | mfEtaUnder ν τ hη hζ q.1 ((τ q.1).ζ q.2) ≤ ((τ q.1).η q.2 : EReal) ∧
          ((τ q.1).η q.2 : EReal) ≤ mfEtaOver ν τ hη hζ q.1 ((τ q.1).ζ q.2)}) := by
    ext q
    simp only [mfGoodMark, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      Set.mem_ofPred_eq, imp_iff_not_or, not_not, ne_eq]
  rw [heq]
  exact (hζ0.compl.union (hη0.union hB0)).inter (hζ0.union hBz)

private lemma ae_mfGoodMark_of_finite_range {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    {t : T} (hfin : (Set.range (τ t).ζ).Finite) :
    ∀ᵐ e ∂ν, (t, e) ∈ mfGoodMark ν τ hη hζ := by
  have h0 : ∀ᵐ e ∂ν, (τ t).ζ e = 0 → (τ t).η e = 0 ∨
      (mfEtaUnder ν τ hη hζ t 0 ≤ ((τ t).η e : EReal) ∧
        ((τ t).η e : EReal) ≤ mfEtaOver ν τ hη hζ t 0) := by
    have hinf0 : ∀ᵐ e ∂(ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}),
        mfEtaUnder ν τ hη hζ t 0 ≤ ((τ t).η e : EReal) := by
      rw [mfEtaUnder_zero, jumpEssInf_def]; exact ae_essInf_le (f := fun e ↦ ((τ t).η e : EReal))
    have hsup0 : ∀ᵐ e ∂(ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}),
        ((τ t).η e : EReal) ≤ mfEtaOver ν τ hη hζ t 0 := by
      rw [mfEtaOver_zero, jumpEssSup_def]; exact ae_le_essSup (f := fun e ↦ ((τ t).η e : EReal))
    have hres := (ae_restrict_iff' (((τ t).ζ_meas (measurableSet_singleton 0)).inter
      ((τ t).η_meas (measurableSet_singleton 0).compl))).mp (hinf0.and hsup0)
    filter_upwards [hres] with e he hζ0
    by_cases hη0 : (τ t).η e = 0
    · exact Or.inl hη0
    · exact Or.inr (he ⟨hζ0, hη0⟩)
  have h_atom (z : ℝ) (hz : z ≠ 0) : ∀ᵐ e ∂ν, (τ t).ζ e = z →
      mfEtaUnder ν τ hη hζ t z ≤ ((τ t).η e : EReal) ∧
        ((τ t).η e : EReal) ≤ mfEtaOver ν τ hη hζ t z := by
    by_cases hpos : 0 < ν {e | (τ t).ζ e = z}
    · have hand_inf : ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)),
          mfEtaUnder ν τ hη hζ t z ≤ ((τ t).η e : EReal) := by
        rw [mfEtaUnder_of_ne_zero _ _ _ _ _ hz, jumpEssInf_def]
        exact ae_essInf_le (f := fun e ↦ ((τ t).η e : EReal))
      have hand_sup : ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)),
          ((τ t).η e : EReal) ≤ mfEtaOver ν τ hη hζ t z := by
        rw [mfEtaOver_of_ne_zero _ _ _ _ _ hz, jumpEssSup_def]
        exact ae_le_essSup (f := fun e ↦ ((τ t).η e : EReal))
      have hand := hand_inf.and hand_sup
      rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz hpos, ae_iff, smul_apply, smul_eq_mul,
        mul_eq_zero, ENNReal.inv_eq_zero] at hand
      exact (ae_restrict_iff' ((τ t).ζ_meas (measurableSet_singleton z))).mp
        (ae_iff.mpr (hand.resolve_left (measure_ne_top ν _)))
    · push Not at hpos
      exact (ae_iff.mpr (by simpa using nonpos_iff_eq_zero.mp hpos)).mono fun e he hζz ↦
        absurd hζz he
  have h_fin_atoms :
      ∀ᵐ e ∂ν, ∀ z ∈ ((hfin.toFinset.erase 0 : Finset ℝ) : Set ℝ), (τ t).ζ e = z →
        mfEtaUnder ν τ hη hζ t z ≤ ((τ t).η e : EReal) ∧
          ((τ t).η e : EReal) ≤ mfEtaOver ν τ hη hζ t z :=
    (ae_ball_iff (hfin.toFinset.erase 0).countable_toSet).mpr fun z hz ↦
      h_atom z (Finset.ne_of_mem_erase hz)
  filter_upwards [h0, h_fin_atoms] with e he0 hez
  refine ⟨he0, fun hne ↦ ?_⟩
  exact hez ((τ t).ζ e)
    (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr ⟨e, rfl⟩⟩)) rfl

private lemma ae_poisson_restrict_mfGoodMark {T Ω E : Type*} [MeasurableSpace T]
    [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {ν : Measure E} [IsFiniteMeasure ν]
    {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (τ : T → InvestorType E) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (hae_fin : ∀ᵐ t ∂𝕋, (Set.range (τ t).ζ).Finite) (T_hor : ℝ≥0) :
    ∀ᵐ p ∂(𝕋.prod P), N p.2 (Set.Ioc 0 T_hor ×ˢ Set.univ) < ∞ ∧
      ∀ᵐ q ∂((N p.2).restrict (Set.Ioc 0 T_hor ×ˢ Set.univ)),
        (p.1, q.2) ∈ mfGoodMark ν τ hη hζ := by
  have := hN.isProbabilityMeasure
  let B_T : Set (ℝ≥0 × E) := Set.Ioc 0 T_hor ×ˢ Set.univ
  have hBT_m : MeasurableSet B_T := measurableSet_Ioc.prod MeasurableSet.univ
  have hBT_fin : (nnvolume.prod ν) B_T < ∞ := by
    rw [Measure.prod_prod, nnvolume_Ioc, tsub_zero]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν Set.univ)
  have hae_fin_BT : ∀ᵐ p ∂(𝕋.prod P), N p.2 B_T < ∞ :=
    (measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.ae
      (hN.ae_lt_top hBT_m hBT_fin)
  let ξ_fin : Kernel (T × Ω) (ℝ≥0 × E) :=
    { toFun := fun p ↦ if N p.2 B_T < ∞ then (N p.2).restrict B_T else 0
      measurable' := by
        rw [Measure.measurable_measure]
        intro A hA
        have hfin_m : MeasurableSet {p : T × Ω | N p.2 B_T < ∞} :=
          measurableSet_lt
            ((Measure.measurable_coe hBT_m).comp (hN.measurable.comp measurable_snd))
            measurable_const
        have hres_m : Measurable (fun p : T × Ω ↦ (N p.2).restrict B_T A) := by
          simp_rw [Measure.restrict_apply hA]
          exact (Measure.measurable_coe (hA.inter hBT_m)).comp
            (hN.measurable.comp measurable_snd)
        have heq : (fun p : T × Ω ↦
              (if N p.2 B_T < ∞ then (N p.2).restrict B_T else 0) A) =
            fun p : T × Ω ↦ if N p.2 B_T < ∞ then (N p.2).restrict B_T A else 0 := by
          ext p; by_cases h : N p.2 B_T < ∞ <;> simp [h]
        rw [heq]; exact Measurable.ite hfin_m hres_m measurable_const }
  have hξ_fin (p : T × Ω) : IsFiniteMeasure (ξ_fin p) := by
    refine ⟨?_⟩
    change (if N p.2 B_T < ∞ then (N p.2).restrict B_T else 0) Set.univ < ∞
    split_ifs with h
    · rwa [Measure.restrict_apply_univ]
    · simp
  let BadPair : Set ((T × Ω) × (ℝ≥0 × E)) :=
    {u | (u.1.1, u.2.2) ∉ mfGoodMark ν τ hη hζ}
  have hGM_m : MeasurableSet (mfGoodMark ν τ hη hζ) := measurableSet_mfGoodMark ν τ hη hζ
  have hBadPair_m : MeasurableSet BadPair :=
    hGM_m.compl.preimage ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp
      measurable_snd))
  have hm_ker : Measurable (fun p : T × Ω ↦ ξ_fin p (Prod.mk p ⁻¹' BadPair)) :=
    Kernel.measurable_kernel_prodMk_left_of_finite hBadPair_m hξ_fin
  have hint_zero : ∫⁻ p : T × Ω, ξ_fin p (Prod.mk p ⁻¹' BadPair) ∂(𝕋.prod P) = 0 := by
    rw [lintegral_prod _ hm_ker.aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae_fin] with t₀ ht₀
    simp only [Pi.zero_apply]
    let Bad_t₀ : Set E := {e | (t₀, e) ∉ mfGoodMark ν τ hη hζ}
    have hBad_t₀_m : MeasurableSet Bad_t₀ := hGM_m.compl.preimage measurable_prodMk_left
    have hBad_t₀_null : ν Bad_t₀ = 0 := ae_iff.mp (ae_mfGoodMark_of_finite_range ν τ hη hζ ht₀)
    have hle : ∫⁻ ω : Ω, ξ_fin (t₀, ω) (Prod.mk (t₀, ω) ⁻¹' BadPair) ∂P ≤
        ∫⁻ ω : Ω, N ω (Set.Ioc 0 T_hor ×ˢ Bad_t₀) ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      change (if N ω B_T < ∞ then (N ω).restrict B_T else 0) (Prod.mk (t₀, ω) ⁻¹' BadPair) ≤ _
      split_ifs with hlt
      · rw [Measure.restrict_apply (hBadPair_m.preimage measurable_prodMk_left)]
        exact measure_mono fun q ⟨hq1, hq2⟩ ↦ ⟨hq2.1, hq1⟩
      · exact bot_le
    have heq_bind : ∫⁻ ω : Ω, N ω (Set.Ioc 0 T_hor ×ˢ Bad_t₀) ∂P = 0 := by
      have hb := congrArg (fun m : Measure (ℝ≥0 × E) ↦ m (Set.Ioc 0 T_hor ×ˢ Bad_t₀)) hN.bind_eq
      rw [Measure.bind_apply (measurableSet_Ioc.prod hBad_t₀_m) hN.measurable.aemeasurable,
        Measure.prod_prod, hBad_t₀_null, mul_zero] at hb
      exact hb
    exact le_antisymm (hle.trans_eq heq_bind) bot_le
  filter_upwards [hae_fin_BT, (lintegral_eq_zero_iff hm_ker).mp hint_zero] with p hfin_p h0_p
  refine ⟨hfin_p, ?_⟩
  change (if N p.2 B_T < ∞ then (N p.2).restrict B_T else 0) (Prod.mk p ⁻¹' BadPair) = 0 at h0_p
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hfin_p hn)] at h0_p
  exact ae_iff.mpr (by simpa only [BadPair, Set.preimage_ofPred_eq, Set.mem_ofPred_eq,
    not_not] using h0_p)

private lemma exists_goodType_c_jmp {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋]
    {ν : Measure E} [IsFiniteMeasure ν] {τ : T → InvestorType E}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 ν τ hη hζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    ∃ (c_jmp M c₀ : ℝ) (goodT : Set T), 0 < c_jmp ∧ c_jmp ≤ 1 ∧ 0 < c₀ ∧
      MeasurableSet goodT ∧ 𝕋 goodTᶜ = 0 ∧ ∀ t₀ ∈ goodT,
        |(τ t₀).r| + |(τ t₀).κ| + (τ t₀).σ + (τ t₀).σ₀ + (τ t₀).α ≤ M ∧
        (∀ z : ℝ, (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ t₀ z ∧
          mfEtaUnder ν τ hη hζ t₀ z ≤ ((-c₀ : ℝ) : EReal)) ∧
        (Set.range (τ t₀).ζ).Finite ∧
        ∀ e x, (t₀, e) ∈ mfGoodMark ν τ hη hζ →
          x ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t₀ ((τ t₀).ζ e) →
          c_jmp ≤ 1 + x * (τ t₀).η e := by
  have hadm' := (isAdmissibleMFTypeDist_iff 𝕋 ν τ hη hζ).mp hadm
  obtain ⟨M, hM_ae⟩ := hadm'.2.2.2.1.1
  obtain ⟨c₀, hc₀_pos, hc₀_ae⟩ := hadm'.2.2.2.2.1
  by_cases hfin : HasFiniteMeasureSupport 𝕋
  · obtain ⟨S, hS⟩ := hasFiniteMeasureSupport_iff.mp hfin
    have hS_ne : S.Nonempty := by rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hS
    let c_jmp : ℝ := S.inf' hS_ne (fun t ↦ min (aFin t) (bFin t))
    have hc_pos : 0 < c_jmp :=
      (Finset.lt_inf'_iff _).mpr fun t _ ↦ lt_min (haFin t).1 (hbFin t).1
    obtain ⟨ts, hts⟩ := hS_ne
    have hc_le1 : c_jmp ≤ 1 :=
      (Finset.inf'_le _ hts).trans ((min_le_left _ _).trans (haFin ts).2)
    let P_good (t : T) : Prop :=
      t ∈ S ∧ |(τ t).r| + |(τ t).κ| + (τ t).σ + (τ t).σ₀ + (τ t).α ≤ M ∧
        (∀ z : ℝ, (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ t z ∧
          mfEtaUnder ν τ hη hζ t z ≤ ((-c₀ : ℝ) : EReal)) ∧
        (Set.range (τ t).ζ).Finite
    have hae : ∀ᵐ t ∂𝕋, P_good t := (ae_iff.mpr hS).and (hM_ae.and (hc₀_ae.and hadm'.2.2.1))
    let goodT : Set T := (toMeasurable 𝕋 {t | ¬ P_good t})ᶜ
    refine ⟨c_jmp, M, c₀, goodT, hc_pos, hc_le1, hc₀_pos,
      (measurableSet_toMeasurable 𝕋 _).compl, ?_, ?_⟩
    · rw [compl_compl]; exact (measure_toMeasurable _).trans (ae_iff.mp hae)
    · intro t₀ ht₀
      have ht_g : P_good t₀ := by by_contra hn; exact ht₀ (subset_toMeasurable 𝕋 _ hn)
      refine ⟨ht_g.2.1, ht_g.2.2.1, ht_g.2.2.2, fun e x he hx ↦ ?_⟩
      rw [mfBarPhi_of_hasFiniteMeasureSupport hfin, mfBarPhiFinite_def,
        mfEtaOver_def, mfEtaUnder_def] at hx
      have hcle : c_jmp ≤ min (aFin t₀) (bFin t₀) := Finset.inf'_le _ ht_g.1
      by_cases hζ0 : (τ t₀).ζ e = 0
      · rcases he.1 hζ0 with hη0 | ⟨hl, hu⟩
        · rw [hη0, mul_zero, add_zero]; exact hc_le1
        · rw [hζ0] at hx
          dsimp only at hl hu; rw [mfEtaUnder_def] at hl; rw [mfEtaOver_def] at hu
          exact hcle.trans (jump_return_pointwise_lower_of_mem_Icc ν (τ t₀).η (τ t₀).ζ
            (fun z' ↦ mfTypeKernel ν τ hη hζ (t₀, z')) (haFin t₀).2 (hbFin t₀).2 hl hu hx)
      · obtain ⟨hl, hu⟩ := he.2 hζ0
        dsimp only at hl hu; rw [mfEtaUnder_def] at hl; rw [mfEtaOver_def] at hu
        exact hcle.trans (jump_return_pointwise_lower_of_mem_Icc ν (τ t₀).η (τ t₀).ζ
          (fun z' ↦ mfTypeKernel ν τ hη hζ (t₀, z')) (haFin t₀).2 (hbFin t₀).2 hl hu hx)
  · let c_jmp : ℝ := min aInf bInf
    let P_good (t : T) : Prop :=
      |(τ t).r| + |(τ t).κ| + (τ t).σ + (τ t).σ₀ + (τ t).α ≤ M ∧
        (∀ z : ℝ, (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ t z ∧
          mfEtaUnder ν τ hη hζ t z ≤ ((-c₀ : ℝ) : EReal)) ∧
        (Set.range (τ t).ζ).Finite
    have hae : ∀ᵐ t ∂𝕋, P_good t := hM_ae.and (hc₀_ae.and hadm'.2.2.1)
    let goodT : Set T := (toMeasurable 𝕋 {t | ¬ P_good t})ᶜ
    refine ⟨c_jmp, M, c₀, goodT, lt_min haInf.1 hbInf.1, (min_le_left _ _).trans haInf.2,
      hc₀_pos, (measurableSet_toMeasurable 𝕋 _).compl, ?_, ?_⟩
    · rw [compl_compl]; exact (measure_toMeasurable _).trans (ae_iff.mp hae)
    · intro t₀ ht₀
      have ht_g : P_good t₀ := by by_contra hn; exact ht₀ (subset_toMeasurable 𝕋 _ hn)
      refine ⟨ht_g.1, ht_g.2.1, ht_g.2.2, fun e x he hx ↦ ?_⟩
      rw [mfBarPhi_of_not_hasFiniteMeasureSupport hfin, mfBarPhiInfinite_def,
        mfEtaOver_def, mfEtaUnder_def] at hx
      by_cases hζ0 : (τ t₀).ζ e = 0
      · rcases he.1 hζ0 with hη0 | ⟨hl, hu⟩
        · rw [hη0, mul_zero, add_zero]; exact (min_le_left _ _).trans haInf.2
        · rw [hζ0] at hx
          dsimp only at hl hu; rw [mfEtaUnder_def] at hl; rw [mfEtaOver_def] at hu
          exact jump_return_pointwise_lower_of_mem_Icc ν (τ t₀).η (τ t₀).ζ
            (fun z' ↦ mfTypeKernel ν τ hη hζ (t₀, z')) haInf.2 hbInf.2 hl hu hx
      · obtain ⟨hl, hu⟩ := he.2 hζ0
        dsimp only at hl hu; rw [mfEtaUnder_def] at hl; rw [mfEtaOver_def] at hu
        exact jump_return_pointwise_lower_of_mem_Icc ν (τ t₀).η (τ t₀).ζ
          (fun z' ↦ mfTypeKernel ν τ hη hζ (t₀, z')) haInf.2 hbInf.2 hl hu hx

private lemma mfWealth_drift_lower_bound {T Ω E : Type*} [MeasurableSpace T]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {𝕋 : Measure T} {ν : Measure E} [IsFiniteMeasure ν]
    {τ : T → InvestorType E} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {M c₀ : ℝ} (hc₀_pos : 0 < c₀) {T_hor : ℝ≥0} {φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ}
    (hφ0 : ∀ s : ℝ≥0, ∀ p : T × Ω,
      φ_hat ((s, p), 0) ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf p.1 0)
    {p : T × Ω} (hφ0_meas : Measurable (fun s : ℝ≥0 ↦ φ_hat ((s, p), 0)))
    (hpM : |(τ p.1).r| + |(τ p.1).κ| + (τ p.1).σ + (τ p.1).σ₀ + (τ p.1).α ≤ M)
    (hp_eta : ∀ z : ℝ, (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ p.1 z ∧
      mfEtaUnder ν τ hη hζ p.1 z ≤ ((-c₀ : ℝ) : EReal))
    {t : ℝ≥0} (ht : t ≤ T_hor) :
    Real.exp (-(T_hor : ℝ) * (max 0 M + c₀⁻¹ * (2 * max 0 M))) ≤
      Real.exp (∫ s in Set.Ioc 0 t,
        ((τ p.1).r + φ_hat ((s, p), 0) * ((τ p.1).κ - (τ p.1).r)) ∂nnvolume) := by
  let D : ℝ := max 0 M + c₀⁻¹ * (2 * max 0 M)
  have hD0 : 0 ≤ D := add_nonneg (le_max_left 0 M) (mul_nonneg (inv_nonneg.mpr hc₀_pos.le)
    (mul_nonneg (by norm_num) (le_max_left 0 M)))
  have hr_le : |(τ p.1).r| ≤ max 0 M := le_max_of_le_right
    (by linarith [abs_nonneg (τ p.1).κ, (τ p.1).σ_nonneg, (τ p.1).σ₀_nonneg, (τ p.1).α_pos, hpM])
  have hκ_le : |(τ p.1).κ| ≤ max 0 M := le_max_of_le_right
    (by linarith [abs_nonneg (τ p.1).r, (τ p.1).σ_nonneg, (τ p.1).σ₀_nonneg, (τ p.1).α_pos, hpM])
  have hdr_bdd (s : ℝ≥0) : |(τ p.1).r + φ_hat ((s, p), 0) * ((τ p.1).κ - (τ p.1).r)| ≤ D := by
    have hφ_le := abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos hp_eta (hφ0 s p)
    have hsub_le : |(τ p.1).κ - (τ p.1).r| ≤ 2 * max 0 M := (abs_sub _ _).trans (by linarith)
    calc |(τ p.1).r + φ_hat ((s, p), 0) * ((τ p.1).κ - (τ p.1).r)|
        ≤ |(τ p.1).r| + |φ_hat ((s, p), 0)| * |(τ p.1).κ - (τ p.1).r| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ D := add_le_add hr_le
          (mul_le_mul hφ_le hsub_le (abs_nonneg _) (inv_nonneg.mpr hc₀_pos.le))
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc, tsub_zero]; exact ENNReal.coe_ne_top)
  have hdr_int : IntegrableOn
      (fun s ↦ (τ p.1).r + φ_hat ((s, p), 0) * ((τ p.1).κ - (τ p.1).r))
      (Set.Ioc 0 t) nnvolume :=
    Integrable.of_bound
      ((measurable_const.add ((hφ0_meas).mul measurable_const)).stronglyMeasurable
        |>.aestronglyMeasurable)
      D (.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hdr_bdd s)
  have h_int_c : ∫ _ in Set.Ioc 0 t, (-D) ∂nnvolume = (t : ℝ) * (-D) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal]
  have h_le_c : -(T_hor : ℝ) * D ≤ (t : ℝ) * (-D) := by
    have htR : (t : ℝ) ≤ T_hor := NNReal.coe_le_coe.mpr ht
    nlinarith [hD0]
  exact Real.exp_le_exp.mpr
    (h_le_c.trans (h_int_c.symm.trans_le
      (integral_mono (integrable_const (-D)) hdr_int fun s ↦ (abs_le.mp (hdr_bdd s)).1)))

private lemma mfWealth_jump_lower_bound {T Ω E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E]
    (N : Ω → Measure (ℝ≥0 × E)) (τ : T → InvestorType E)
    {T_hor : ℝ≥0} {φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ}
    {p : T × Ω} (hBT_fin : N p.2 (Set.Ioc 0 T_hor ×ˢ Set.univ) < ∞)
    (hN_int : (N p.2).IsIntegerValued)
    {c_jmp : ℝ} (hc_jmp_pos : 0 < c_jmp) (hc_jmp_le1 : c_jmp ≤ 1)
    {t : ℝ≥0} (ht : t ≤ T_hor)
    (h_jmp : ∀ᵐ q ∂((N p.2).restrict (Set.Ioc 0 t ×ˢ Set.univ)),
      c_jmp ≤ 1 + φ_hat ((q.1, p), (τ p.1).ζ q.2) * (τ p.1).η q.2) :
    Real.exp ((N p.2).real (Set.Ioc 0 T_hor ×ˢ Set.univ) * Real.log c_jmp) ≤
      Real.exp (∫ q in Set.Ioc 0 t ×ˢ Set.univ,
        Real.log (1 + φ_hat ((q.1, p), (τ p.1).ζ q.2) * (τ p.1).η q.2) ∂(N p.2)) := by
  let B_T : Set (ℝ≥0 × E) := Set.Ioc 0 T_hor ×ˢ Set.univ
  let g_jmp (q : ℝ≥0 × E) : ℝ :=
    Real.log (1 + φ_hat ((q.1, p), (τ p.1).ζ q.2) * (τ p.1).η q.2)
  have : IsFiniteMeasure ((N p.2).restrict B_T) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hg_int_BT : IntegrableOn g_jmp B_T (N p.2) :=
    integrable_of_isIntegerValued_of_isFiniteMeasure hN_int.restrict g_jmp
  have hsub_t : Set.Ioc 0 t ×ˢ Set.univ ⊆ B_T := Set.prod_mono_left (Set.Ioc_subset_Ioc_right ht)
  have hg_int_t : IntegrableOn g_jmp (Set.Ioc 0 t ×ˢ Set.univ) (N p.2) := hg_int_BT.mono_set hsub_t
  have hfin_t : (N p.2) (Set.Ioc 0 t ×ˢ Set.univ) < ∞ := (measure_mono hsub_t).trans_lt hBT_fin
  have : IsFiniteMeasure ((N p.2).restrict (Set.Ioc 0 t ×ˢ Set.univ)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h_int_logc : ∫ _ in Set.Ioc 0 t ×ˢ Set.univ, Real.log c_jmp ∂(N p.2) =
      (N p.2).real (Set.Ioc 0 t ×ˢ Set.univ) * Real.log c_jmp := by
    rw [setIntegral_const, smul_eq_mul]
  have h_mul : (N p.2).real B_T * Real.log c_jmp ≤
      (N p.2).real (Set.Ioc 0 t ×ˢ Set.univ) * Real.log c_jmp :=
    mul_le_mul_of_nonpos_right (measureReal_mono hsub_t hBT_fin.ne)
      (Real.log_nonpos hc_jmp_pos.le hc_jmp_le1)
  exact Real.exp_le_exp.mpr (h_mul.trans (h_int_logc.symm.trans_le
    (integral_mono_ae (integrable_const (Real.log c_jmp)) hg_int_t
      (h_jmp.mono fun _ hq ↦ Real.log_le_log hc_jmp_pos hq))))

/-- **Representative wealth uniform positivity and jump-signal consistency (`Proposition 3.3`,
`main.tex` L790–799)**: for any admissible strategy
`φ_hat ∈ \bar{\mathcal{A}}`, `mfWealth` is `𝕋.prod P`-almost surely uniformly bounded away from
zero on `[0, T_hor]`, the realized strategy `q ↦ φ_hat (q, mfSignalProcess N τ q.1 q.2)` is
measurable for `meyerSigmaField (mfFullFiltration mT ℱ) (mfSignalProcess N τ)`, and jump returns
remain uniformly bounded away from zero by `c_jmp > 0` while evaluating at the instantaneous mark
signal. -/
theorem mfWealth_pos_of_admissible {T Ω E : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] {ν : Measure E} [IsFiniteMeasure ν]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hcW0 : ∀ᵐ ω ∂P, Continuous (fun t ↦ W0 t ω))
    {N : Ω → Measure (ℝ≥0 × E)} (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (hadm : IsAdmissibleMFTypeDist 𝕋 ν τ hη hζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    (T_hor : ℝ≥0) {φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ}
    (hAdm : IsAdmissibleMFStrategy ℱ T_hor (mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf) φ_hat) :
    (∀ᵐ p ∂(𝕋.prod P),
      ∃ c : ℝ, 0 < c ∧ ∀ t ≤ T_hor, c ≤ mfWealth 𝕋 hW hW0 N τ φ_hat t p) ∧
    Measurable[meyerSigmaField (mfFullFiltration mT ℱ) (mfSignalProcess N τ)]
      (fun q : ℝ≥0 × (T × Ω) ↦ φ_hat (q, mfSignalProcess N τ q.1 q.2)) ∧
    (∃ c_jmp : ℝ, 0 < c_jmp ∧
      ∀ᵐ p ∂(𝕋.prod P), ∀ t ≤ T_hor,
        ∀ᵐ q ∂((N p.2).restrict (Set.Ioc 0 t ×ˢ Set.univ)),
          c_jmp ≤ 1 + φ_hat ((q.1, p), (τ p.1).ζ q.2) * (τ p.1).η q.2 ∧
          φ_hat ((q.1, p), mfSignalProcess N τ q.1 p) = φ_hat ((q.1, p), (τ p.1).ζ q.2)) := by
  have := hN.isProbabilityMeasure
  have hadm' := (isAdmissibleMFTypeDist_iff 𝕋 ν τ hη hζ).mp hadm
  have hAdm' :=
    (isAdmissibleMFStrategy_iff ℱ T_hor (mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf) φ_hat).mp hAdm
  obtain ⟨c_jmp, M, c₀, goodT, hc_jmp_pos, hc_jmp_le1, hc₀_pos, _, hgood_null, hgood⟩ :=
    exists_goodType_c_jmp hadm haFin hbFin haInf hbInf
  have hgood_prod : ∀ᵐ p : T × Ω ∂(𝕋.prod P), p.1 ∈ goodT := by
    have hnull_prod : (𝕋.prod P) (goodTᶜ ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hgood_null, zero_mul]
    exact Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull_prod) fun p hp ↦
      by_contra fun hn ↦ hp ⟨hn, trivial⟩
  have hφ_meas : Measurable φ_hat :=
    hAdm'.1.mono (MeasurableSpace.prod_mono (mfFullFiltration mT ℱ).predictable_le_prod le_rfl)
      le_rfl
  have hφ0_meas (p : T × Ω) : Measurable (fun s : ℝ≥0 ↦ φ_hat ((s, p), 0)) :=
    hφ_meas.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  let K : ℝ := max 0 M * c₀⁻¹
  have hbd_vol (t₀ : T) (ht₀ : t₀ ∈ goodT) (s : ℝ≥0) (ω : Ω) :
      |(τ t₀).σ * φ_hat ((s, (t₀, ω)), 0)| ≤ K ∧
        |(τ t₀).σ₀ * φ_hat ((s, (t₀, ω)), 0)| ≤ K := by
    have hg := hgood t₀ ht₀
    have hφ_le := abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos hg.2.1
      (hAdm'.2.2 s (t₀, ω))
    have hσ_le : (τ t₀).σ ≤ max 0 M := le_max_of_le_right
      (by linarith [abs_nonneg (τ t₀).r, abs_nonneg (τ t₀).κ, (τ t₀).σ₀_nonneg, (τ t₀).α_pos,
        hg.1])
    have hσ₀_le : (τ t₀).σ₀ ≤ max 0 M := le_max_of_le_right
      (by linarith [abs_nonneg (τ t₀).r, abs_nonneg (τ t₀).κ, (τ t₀).σ_nonneg, (τ t₀).α_pos,
        hg.1])
    exact ⟨by rw [abs_mul, abs_of_nonneg (τ t₀).σ_nonneg]
              exact mul_le_mul hσ_le hφ_le (abs_nonneg _) (le_max_left 0 M),
           by rw [abs_mul, abs_of_nonneg (τ t₀).σ₀_nonneg]
              exact mul_le_mul hσ₀_le hφ_le (abs_nonneg _) (le_max_left 0 M)⟩
  let H : ℝ≥0 → T × Ω → ℝ := fun s p ↦ (τ p.1).σ * φ_hat ((s, p), 0)
  let H0 : ℝ≥0 → T × Ω → ℝ := fun s p ↦ (τ p.1).σ₀ * φ_hat ((s, p), 0)
  have hcont_W := ae_continuous_stochasticExp_lift_of_bound (H := H) hW hcW hgood_null
    (fun p ↦ measurable_const.mul (hφ0_meas p)) (fun t₀ ht₀ s ω ↦ (hbd_vol t₀ ht₀ s ω).1)
  have hcont_W0 := ae_continuous_stochasticExp_lift_of_bound (H := H0) hW0 hcW0 hgood_null
    (fun p ↦ measurable_const.mul (hφ0_meas p)) (fun t₀ ht₀ s ω ↦ (hbd_vol t₀ ht₀ s ω).2)
  have hgoodMark := ae_poisson_restrict_mfGoodMark hN τ hη hζ hadm'.2.2.1 T_hor
  have hmark_sig := (measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.ae
    (ae_forall_jump_signalProcess_eq_mark hN)
  have hN_int_ae := (measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.ae
    hN.ae_isIntegerValued
  have h_jmp_all : ∀ᵐ p ∂(𝕋.prod P), ∀ t ≤ T_hor,
      ∀ᵐ q ∂((N p.2).restrict (Set.Ioc 0 t ×ˢ Set.univ)),
        c_jmp ≤ 1 + φ_hat ((q.1, p), (τ p.1).ζ q.2) * (τ p.1).η q.2 ∧
        φ_hat ((q.1, p), mfSignalProcess N τ q.1 p) = φ_hat ((q.1, p), (τ p.1).ζ q.2) := by
    filter_upwards [hgood_prod, hgoodMark, hmark_sig] with p hp_good ⟨_, hBT_gm⟩ hsig t ht
    have hsub_t : (Set.Ioc 0 t ×ˢ (Set.univ : Set E)) ⊆ Set.Ioc 0 T_hor ×ˢ Set.univ :=
      Set.prod_mono_left (Set.Ioc_subset_Ioc_right ht)
    have hres_le : (N p.2).restrict (Set.Ioc 0 t ×ˢ Set.univ) ≤
        (N p.2).restrict (Set.Ioc 0 T_hor ×ˢ Set.univ) :=
      Measure.restrict_mono hsub_t le_rfl
    filter_upwards [ae_mono hres_le hBT_gm,
      ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ),
      ae_restrict_of_ae (hsig (τ p.1).ζ)] with q hgm hq_mem hq_sig
    refine ⟨(hgood p.1 hp_good).2.2.2 q.2 _ hgm
        (hAdm'.2.1 q.1 (hq_mem.1.2.trans ht) p ((τ p.1).ζ q.2)), ?_⟩
    rw [mfSignalProcess_apply, hq_sig]
  refine ⟨?_, measurable_comp_meyerSigmaField hAdm'.1, ⟨c_jmp, hc_jmp_pos, h_jmp_all⟩⟩
  let hW_lift := mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW
  let hW0_lift := mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW0
  filter_upwards [hgood_prod, hcont_W, hcont_W0, hgoodMark, hN_int_ae, h_jmp_all]
    with p hp_good hc_W hc_W0 ⟨hBT_fin, _⟩ hN_int hjmp_p
  obtain ⟨cW, hcW_pos, hcW_le⟩ :=
    exists_pos_lower_bound_of_continuous_pos hc_W (fun t ↦ hW_lift.stochasticExp_pos H t p) T_hor
  obtain ⟨cW0, hcW0_pos, hcW0_le⟩ :=
    exists_pos_lower_bound_of_continuous_pos hc_W0 (fun t ↦ hW0_lift.stochasticExp_pos H0 t p) T_hor
  let c_drift : ℝ := Real.exp (-(T_hor : ℝ) * (max 0 M + c₀⁻¹ * (2 * max 0 M)))
  let c_jump : ℝ := Real.exp ((N p.2).real (Set.Ioc 0 T_hor ×ˢ Set.univ) * Real.log c_jmp)
  refine ⟨(τ p.1).x₀ * c_drift * cW * cW0 * c_jump,
    mul_pos (mul_pos (mul_pos (mul_pos (τ p.1).x₀_pos (Real.exp_pos _)) hcW_pos) hcW0_pos)
      (Real.exp_pos _), fun t ht ↦ ?_⟩
  have hg_p := hgood p.1 hp_good
  have hdrift_exp := mfWealth_drift_lower_bound haFin hbFin haInf hbInf hc₀_pos hAdm'.2.2
    (hφ0_meas p) hg_p.1 hg_p.2.1 ht
  have hjump_exp := mfWealth_jump_lower_bound N τ hBT_fin hN_int hc_jmp_pos hc_jmp_le1 ht
    ((hjmp_p t ht).mono fun _ hq ↦ hq.1)
  rw [mfWealth_def]
  exact mul_le_mul
    (mul_le_mul
      (mul_le_mul
        (mul_le_mul le_rfl hdrift_exp (Real.exp_pos _).le (τ p.1).x₀_pos.le)
        (hcW_le t ht) hcW_pos.le (mul_nonneg (τ p.1).x₀_pos.le (Real.exp_pos _).le))
      (hcW0_le t ht) hcW0_pos.le
      (mul_nonneg (mul_nonneg (τ p.1).x₀_pos.le (Real.exp_pos _).le)
        (hW_lift.stochasticExp_pos _ t p).le))
    hjump_exp (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (mul_nonneg (τ p.1).x₀_pos.le (Real.exp_pos _).le)
      (hW_lift.stochasticExp_pos _ t p).le) (hW0_lift.stochasticExp_pos _ t p).le)

end Papers.arxiv_2503_16039

end
