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

public import Papers.arxiv_2503_16039.MeanFieldBestResponse

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2503_16039.MeyerMarket
import Papers.arxiv_2503_16039.SchauderFixedPointBridge

/-!
# Mean-Field Equilibrium for Finitely Many Types

Section 3.3 (`Theorem 3.11`, `main.tex` L1042–1063)
of arXiv:2503.16039v4 (Bank & Sedrakjan):

* Finite-dimensional compact convex strategy box on `S_good × (insert 0 (range ζ^t))` for
  `HasFiniteMeasureSupport 𝕋`.
* Continuity of `x ↦ mfMeanCommonVol` and `νc`-almost-everywhere continuity of `x ↦ mfMeanJump` on
  the strategy box via dominated convergence, yielding continuity of the best-response fixed-point
  mapping via Berge's maximum theorem (`continuousOn_mfEnvBestResponseZero`,
  `continuousOn_mfEnvBestResponseNonzero`).
* Existence of a signal-driven mean-field equilibrium
  (`mfEquilibrium_exists_of_hasFiniteMeasureSupport`) via Schauder's fixed-point theorem
  (`TauCeti.schauderFixedPoint_compactConvex`) and
  `mfBestResponse_isOptimal_of_hasFiniteMeasureSupport`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039
open scoped Papers.arxiv_2503_16039


/-! ### 1. Finite-Support Integration and Dominated Continuity Helpers -/

section FiniteSupportHelpers

private lemma integral_eq_sum_of_compl_null {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] {𝕋 : Measure T} [IsFiniteMeasure 𝕋] {S : Finset T}
    (hS : 𝕋 (S : Set T)ᶜ = 0) (g : T → ℝ) :
    ∫ t, g t ∂𝕋 = ∑ s ∈ S, 𝕋.real {s} * g s := by
  have hae : g =ᵐ[𝕋] fun t ↦ ∑ s ∈ S, ({s} : Set T).indicator (fun _ ↦ g s) t := by
    have hmem : ∀ᵐ t ∂𝕋, t ∈ (S : Set T) := by rw [ae_iff]; exact hS
    filter_upwards [hmem] with t ht
    rw [Finset.mem_coe] at ht
    rw [Finset.sum_eq_single t
      (fun s _ hst ↦ Set.indicator_of_notMem (by simp [hst.symm]) _)
      (fun hnot ↦ absurd ht hnot)]
    simp
  rw [integral_congr_ae hae, MeasureTheory.integral_finsetSum S fun s _ ↦
    (integrable_const (g s)).indicator (measurableSet_singleton s)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_indicator (measurableSet_singleton s), setIntegral_const, smul_eq_mul]

private lemma prod_integral_eq_sum_of_compl_null {T Ei : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [MeasurableSpace Ei] {𝕋 : Measure T} [IsFiniteMeasure 𝕋]
    {νi : Measure Ei} [IsFiniteMeasure νi] {S : Finset T} (hS : 𝕋 (S : Set T)ᶜ = 0)
    {g : T × Ei → ℝ} (hg : ∀ s ∈ S, Integrable (fun ei ↦ g (s, ei)) νi) :
    ∫ q, g q ∂(𝕋.prod νi) = ∑ s ∈ S, 𝕋.real {s} * ∫ ei, g (s, ei) ∂νi := by
  have hnull_prod : (𝕋.prod νi) ((S : Set T)ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, hS, zero_mul]
  have hae : g =ᵐ[𝕋.prod νi] fun q ↦
      ∑ s ∈ S, (({s} : Set T) ×ˢ (Set.univ : Set Ei)).indicator (fun r ↦ g (s, r.2)) q := by
    have hmem : ∀ᵐ q : T × Ei ∂(𝕋.prod νi), q.1 ∈ (S : Set T) :=
      Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull_prod) fun q hq ↦
        by_contra fun hn ↦ hq ⟨hn, trivial⟩
    filter_upwards [hmem] with q hq
    rw [Finset.mem_coe] at hq
    rw [Finset.sum_eq_single q.1
      (fun s _ hsq ↦ Set.indicator_of_notMem (by simp [hsq.symm]) _)
      (fun hnot ↦ absurd hq hnot)]
    rcases q with ⟨t, ei⟩
    simp
  have hint_term (s : T) (hs : s ∈ S) :
      Integrable
        ((({s} : Set T) ×ˢ (Set.univ : Set Ei)).indicator (fun r : T × Ei ↦ g (s, r.2)))
        (𝕋.prod νi) :=
    ((hg s hs).comp_snd 𝕋).indicator ((measurableSet_singleton s).prod MeasurableSet.univ)
  rw [integral_congr_ae hae, MeasureTheory.integral_finsetSum S hint_term]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [integral_indicator ((measurableSet_singleton s).prod MeasurableSet.univ),
    show (fun r : T × Ei ↦ g (s, r.2)) = fun r ↦ (1 : ℝ) * g (s, r.2) from by ext; simp,
    setIntegral_prod_mul (fun _ : T ↦ (1 : ℝ)) (fun ei : Ei ↦ g (s, ei)) {s} Set.univ,
    setIntegral_const, smul_eq_mul, mul_one, setIntegral_univ]

private lemma continuousOn_integral_of_dominated {X α : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace α] {μ : Measure α} {S : Set X}
    {F : X → α → ℝ} {bound : α → ℝ}
    (hF_meas : ∀ x ∈ S, AEStronglyMeasurable (F x) μ)
    (hbound_int : Integrable bound μ)
    (h_bound : ∀ x ∈ S, ∀ᵐ a ∂μ, ‖F x a‖ ≤ bound a)
    (h_cont : ∀ᵐ a ∂μ, ContinuousOn (fun x ↦ F x a) S) :
    ContinuousOn (fun x ↦ ∫ a, F x a ∂μ) S := by
  intro x₀ hx₀
  exact tendsto_integral_filter_of_dominated_convergence bound
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hF_meas x hx)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ h_bound x hx)
    hbound_int (h_cont.mono fun a ha ↦ ha x₀ hx₀)

private lemma ae_all_jump_lower_of_goodType {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    {M c₀ : ℝ} {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ᵐ e ∂(νc.prod νi), ∀ φ ∈ barPhi t ((τ t).ζ e), δ₀ ≤ 1 + φ * (τ t).η e := by
  have : IsFiniteMeasure (lam • νc.prod νi) :=
    ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  let ν := lam • νc.prod νi
  have : IsFiniteMeasure ν := ‹_›
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  have hfin_t := ((isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht).2.2.2.1
  obtain ⟨δ₀, hδ_pos, hδ_le1, hz0, hznz⟩ :=
    mfBarPhi_jump_lower_bound (𝕋 := 𝕋) (ν := ν) (τ := τ) (hη := hη) (hζ := hζ)
      haFin hbFin haInf hbInf t
  have hz0' := (ae_restrict_iff' ((τ t).ζ_meas (measurableSet_singleton 0))).mp hz0
  let act := activeAtomsFinset ν (τ t).ζ hfin_t
  have hact_ae : ∀ z ∈ act, ∀ᵐ e ∂ν, (τ t).ζ e = z →
      ∀ φ ∈ barPhi t z, δ₀ ≤ 1 + φ * (τ t).η e := by
    intro z hz
    obtain ⟨_, hz_ne, hz_pos⟩ := mem_activeAtomsFinset.mp hz
    have hKz := hznz z hz_ne hz_pos
    rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz_ne hz_pos, ae_iff, smul_apply,
      smul_eq_mul, mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top ν _)),
      ← ae_iff] at hKz
    exact (ae_restrict_iff' ((τ t).ζ_meas (measurableSet_singleton z))).mp hKz
  have hae_nu : ∀ᵐ e ∂ν, ∀ φ ∈ barPhi t ((τ t).ζ e), δ₀ ≤ 1 + φ * (τ t).η e := by
    filter_upwards [hz0', (ae_ball_iff act.countable_toSet).mpr hact_ae,
      ae_mem_activeAtomsFinset_of_ne_zero ν hfin_t] with e he0 hez he_act φ hφ
    by_cases hze0 : (τ t).ζ e = 0
    · simpa only [hze0] using he0 hze0 φ (hze0 ▸ hφ)
    · exact hez _ (he_act hze0) rfl φ hφ
  refine ⟨δ₀, hδ_pos, hδ_le1, ?_⟩
  rwa [show ν = (lam : ℝ≥0∞) • (νc.prod νi) from by ext A hA; simp [ν], ae_iff, smul_apply,
    smul_eq_mul, mul_eq_zero, or_iff_right (ENNReal.coe_ne_zero.mpr hlam.ne'), ← ae_iff] at hae_nu

private lemma measurable_override_finset_prod {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] (S : Finset T) (Z : T → Set ℝ)
    (hZ : ∀ t ∈ S, (Z t).Finite) {f₀ : T → ℝ → ℝ} (hf₀ : Measurable (Function.uncurry f₀))
    (g : (t : ↥S) → ↥(Z t.1) → ℝ) :
    Measurable (Function.uncurry fun t z ↦ by
      classical
      exact if ht : t ∈ S then if hz : z ∈ Z t then g ⟨t, ht⟩ ⟨z, hz⟩ else f₀ t z else f₀ t z) := by
  classical
  let pairs : Finset (T × ℝ) :=
    S.attach.biUnion fun t ↦ ((hZ t.1 t.2).toFinset).map
      ⟨fun z ↦ (t.1, z), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let val (p : T × ℝ) : ℝ :=
    if ht : p.1 ∈ S then if hz : p.2 ∈ Z p.1 then g ⟨p.1, ht⟩ ⟨p.2, hz⟩ else f₀ p.1 p.2
    else f₀ p.1 p.2
  have heq : (Function.uncurry fun t z ↦
      if ht : t ∈ S then if hz : z ∈ Z t then g ⟨t, ht⟩ ⟨z, hz⟩ else f₀ t z else f₀ t z) =
      fun q : T × ℝ ↦
        (pairs : Set (T × ℝ))ᶜ.indicator (Function.uncurry f₀) q +
          ∑ p ∈ pairs, ({p} : Set (T × ℝ)).indicator (fun _ ↦ val p) q := by
    ext ⟨t, z⟩
    by_cases hmem : (t, z) ∈ pairs
    · have hmem' : (t, z) ∈ (pairs : Set (T × ℝ)) := hmem
      rw [Set.indicator_of_notMem (by simp [hmem']), zero_add,
        Finset.sum_eq_single (t, z)
          (fun p _ hp ↦ Set.indicator_of_notMem (by simp [hp.symm]) _)
          (fun hnot ↦ absurd hmem hnot)]
      simp [val]
    · have hnmem' : (t, z) ∉ (pairs : Set (T × ℝ)) := hmem
      rw [Set.indicator_of_mem (by simp [hnmem']),
        Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem
          (by intro h; simp only [Set.mem_singleton_iff] at h; exact hmem (h ▸ hp)) _,
        add_zero]
      simp only [Function.uncurry_apply_pair]
      split_ifs with ht hz
      · exfalso; apply hmem
        simp only [pairs, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_map]
        exact ⟨⟨t, ht⟩, z, (Set.Finite.mem_toFinset _).mpr hz, rfl⟩
      · rfl
      · rfl
  have hpairs_m : MeasurableSet (pairs : Set (T × ℝ)) := by
    have : (pairs : Set (T × ℝ)) = ⋃ p ∈ pairs, ({p.1} : Set T) ×ˢ ({p.2} : Set ℝ) := by
      ext ⟨t, z⟩; simp [Prod.ext_iff]
    rw [this]
    exact MeasurableSet.biUnion pairs.countable_toSet fun p _ ↦
      (measurableSet_singleton p.1).prod (measurableSet_singleton p.2)
  rw [heq]
  refine (hf₀.indicator hpairs_m.compl).add (Finset.measurable_sum _ fun p _ ↦ ?_)
  have hsing : ({p} : Set (T × ℝ)) = ({p.1} : Set T) ×ˢ ({p.2} : Set ℝ) := by
    ext ⟨t, z⟩; simp [Prod.ext_iff]
  rw [hsing]
  exact measurable_const.indicator
    ((measurableSet_singleton p.1).prod (measurableSet_singleton p.2))

private lemma continuousOn_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {A : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end FiniteSupportHelpers

/-! ### 2. Theorem 3.11 -/

section FiniteTypeEquilibrium

/-- **Existence of a signal-driven mean-field equilibrium for finitely many investor types
(`Theorem 3.11`, `main.tex` L1042–1063)**:
under `Assumption 3.1` (`IsAdmissibleMFTypeDist`), `HasFiniteMeasureSupport 𝕋`, and nonemptiness
of `barPhi t z` across `(t, z)`, there exists a signal-driven mean-field equilibrium `π_star`. -/
theorem mfEquilibrium_exists_of_hasFiniteMeasureSupport {T Ω Ec Ei : Type*}
    [mT : MeasurableSpace T] [MeasurableSingletonClass T] [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] (hfin : HasFiniteMeasureSupport 𝕋)
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ} (haFin_m : Measurable aFin) (hbFin_m : Measurable bFin)
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    (hne_all : ∀ t z,
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ
        aFin bFin aInf bInf t z).Nonempty)
    (T_hor : ℝ≥0) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
    let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
    let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
    let mF0 : MeasurableSpace (T × Ω) :=
      (mfCommonFiltration P (B true) N (hDrv.isFilteredIndepPreBrownian.2.2.1 true)
        (fun s A hA ↦ hDrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
          (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
          (Set.prod_mono_right (Set.subset_univ _))) T_hor).comap (Prod.snd : T × Ω → Ω)
    ∃ π_star : T → ℝ → ℝ,
      IsSignalDrivenMFEquilibrium 𝕋 P mF0 hW hW0 N τ T_hor barPhi π_star := by
  classical
  dsimp only
  have : IsFiniteMeasure (lam • νc.prod νi) :=
    ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  have : IsFiniteMeasure ν := ‹_›
  let hη := hτ.measurable_η; let hζ := hτ.measurable_ζ
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  let l := mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf
  let u := mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf
  have hl_m : Measurable (Function.uncurry l) :=
    measurable_uncurry_mfBarPhiLeft 𝕋 ν τ hη hζ haFin_m aInf
  have hu_m : Measurable (Function.uncurry u) :=
    measurable_uncurry_mfBarPhiRight 𝕋 ν τ hη hζ hbFin_m bInf
  have hbar (t : T) (z : ℝ) : barPhi t z = Set.Icc (l t z) (u t z) :=
    mfBarPhi_eq_Icc 𝕋 ν τ hη hζ aFin bFin aInf bInf t z
  have hlu (t : T) (z : ℝ) : l t z ≤ u t z := mfBarPhi_Icc_of_nonempty (hne_all t z)
  obtain ⟨S₀, hS₀_null⟩ := hasFiniteMeasureSupport_iff.mp hfin
  obtain ⟨goodT, M, c₀, _, hgood_null, hc₀_pos, hgood⟩ := exists_goodMFTypeSet hadm
  let S_good : Finset T := S₀.filter fun t ↦ 0 < 𝕋 {t} ∧ t ∈ goodT
  have hSgood_null : 𝕋 (S_good : Set T)ᶜ = 0 := by
    let S_zero : Finset T := S₀.filter fun t ↦ 𝕋 {t} = 0
    have hSz_null : 𝕋 (S_zero : Set T) = 0 := by
      have heq : (S_zero : Set T) = ⋃ t ∈ S_zero, ({t} : Set T) := by ext x; simp
      rw [heq]
      exact le_antisymm ((measure_biUnion_finset_le S_zero _).trans_eq
        (Finset.sum_eq_zero fun t ht ↦ (Finset.mem_filter.mp ht).2)) bot_le
    refine measure_mono_null (s := (S_good : Set T)ᶜ)
      (t := (S₀ : Set T)ᶜ ∪ (goodTᶜ ∪ (S_zero : Set T))) (fun t ht ↦ ?_)
      (measure_union_null hS₀_null (measure_union_null hgood_null hSz_null))
    simp only [Finset.mem_coe, Set.mem_compl_iff, Finset.mem_filter, S_good] at ht
    by_cases htS₀ : t ∈ S₀
    · by_cases htg : t ∈ goodT
      · refine Or.inr (Or.inr ?_)
        simp only [Finset.mem_coe, Finset.mem_filter, S_zero]
        exact ⟨htS₀, nonpos_iff_eq_zero.mp (not_lt.mp fun hp ↦ ht ⟨htS₀, hp, htg⟩)⟩
      · exact Or.inr (Or.inl htg)
    · exact Or.inl htS₀
  let sigDom (t : T) : Set ℝ := insert 0 (Set.range (τ t).ζ)
  have hsig_fin (t : T) (ht : t ∈ S_good) : (sigDom t).Finite :=
    Set.Finite.insert 0
      (((isGoodMFType_iff ν τ hη hζ M c₀ t).mp (hgood t (Finset.mem_filter.mp ht).2.2)).2.2.2.1)
  let _ : ∀ t : ↥S_good, Fintype ↥(sigDom t.1) := fun t ↦ (hsig_fin t.1 t.2).fintype
  let BoxType : Type _ := (t : ↥S_good) → ↥(sigDom t.1) → ℝ
  let KBox : Set BoxType := Set.univ.pi fun t ↦ Set.univ.pi fun z ↦ barPhi t.1 z.1
  have hK_comp : IsCompact KBox :=
    isCompact_univ_pi fun t ↦ isCompact_univ_pi fun z ↦ hbar t.1 z.1 ▸ isCompact_Icc
  have hK_conv : Convex ℝ KBox :=
    convex_pi fun t _ ↦ convex_pi fun z _ ↦ hbar t.1 z.1 ▸ convex_Icc _ _
  have hK_ne : KBox.Nonempty :=
    ⟨fun t z ↦ l t.1 z.1, fun t _ z _ ↦ by
      dsimp only; rw [hbar t.1 z.1]; exact ⟨le_rfl, hlu t.1 z.1⟩⟩
  let liftX (x : BoxType) (t : T) (z : ℝ) : ℝ :=
    if ht : t ∈ S_good then if hz : z ∈ sigDom t then x ⟨t, ht⟩ ⟨z, hz⟩ else l t z else l t z
  have hlift_sig (x : BoxType) (hx : x ∈ KBox) : IsSignalDrivenMFStrategy barPhi (liftX x) := by
    refine (isSignalDrivenMFStrategy_iff barPhi _).mpr ⟨?_, fun t z ↦ ?_⟩
    · convert measurable_override_finset_prod S_good sigDom hsig_fin hl_m x using 1
      ext ⟨t, z⟩
      by_cases ht : t ∈ S_good <;> by_cases hz : z ∈ sigDom t <;> simp [liftX, ht, hz]
    · dsimp only [liftX]
      split_ifs with ht hz
      · exact hx ⟨t, ht⟩ trivial ⟨z, hz⟩ trivial
      · rw [hbar t z]; exact ⟨le_rfl, hlu t z⟩
      · rw [hbar t z]; exact ⟨le_rfl, hlu t z⟩
  -- Continuity of `x ↦ mfMeanCommonVol 𝕋 τ (liftX x)` on `KBox`.
  have hm0_cont : ContinuousOn (fun x : BoxType ↦ mfMeanCommonVol 𝕋 τ (liftX x)) KBox := by
    have heq : (fun x : BoxType ↦ mfMeanCommonVol 𝕋 τ (liftX x)) = fun x ↦
        ∑ t ∈ S_good.attach, 𝕋.real {t.1} * ((τ t.1).σ₀ * x t ⟨0, Set.mem_insert 0 _⟩) := by
      ext x
      rw [mfMeanCommonVol_def, integral_eq_sum_of_compl_null hSgood_null, ← S_good.sum_attach]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h0 : (0 : ℝ) ∈ sigDom t.1 := Set.mem_insert 0 _
      simp [liftX, t.2, h0]
    rw [heq]
    refine continuousOn_sum_finset S_good.attach fun t _ ↦ ?_
    let z0 : ↥(sigDom t.1) := ⟨0, Set.mem_insert 0 _⟩
    have ht_cont : Continuous fun x : BoxType ↦ x t :=
      continuous_apply (A := fun s : ↥S_good ↦ ↥(sigDom s.1) → ℝ) t
    have hz_cont : Continuous fun f : ↥(sigDom t.1) → ℝ ↦ f z0 := continuous_apply z0
    exact (continuous_const.mul (continuous_const.mul (hz_cont.comp ht_cont))).continuousOn
  -- `νc`-a.e. continuity of `x ↦ mfMeanJump 𝕋 νi τ (liftX x) ec` on `KBox`.
  have hmc_cont : ∀ᵐ ec ∂νc, ContinuousOn (fun x : BoxType ↦ mfMeanJump 𝕋 νi τ (liftX x) ec)
      KBox := by
    have ht_ec_cont : ∀ t ∈ S_good, ∀ᵐ ec ∂νc,
        (∀ x ∈ KBox, Integrable (fun ei : Ei ↦
          Real.log (1 + liftX x t ((τ t).ζ (ec, ei)) * (τ t).η (ec, ei))) νi) ∧
        ContinuousOn (fun x : BoxType ↦ ∫ ei : Ei,
          Real.log (1 + liftX x t ((τ t).ζ (ec, ei)) * (τ t).η (ec, ei)) ∂νi) KBox := by
      intro t ht
      have hgt := hgood t (Finset.mem_filter.mp ht).2.2
      have hgt' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp hgt
      obtain ⟨δ_t, hδ_pos, _, hae_lo⟩ := ae_all_jump_lower_of_goodType (𝕋 := 𝕋) hlam hgt
        haFin hbFin haInf hbInf
      have hge_nu : ∀ᵐ e ∂(νc.prod νi), -1 ≤ (τ t).η e := by
        have h1 : ∀ᵐ e ∂ν, -1 ≤ (τ t).η e := by
          rw [ae_iff]; simpa only [not_le] using (nonnegJumpCond_iff ν (τ t).η).mp hgt'.1
        rwa [show ν = (lam : ℝ≥0∞) • (νc.prod νi) from by ext A hA; simp [ν], ae_iff, smul_apply,
          smul_eq_mul, mul_eq_zero, or_iff_right (ENNReal.coe_ne_zero.mpr hlam.ne'),
          ← ae_iff] at h1
      have hη_int_prod : Integrable (fun e ↦ |(τ t).η e|) (νc.prod νi) := by
        have h1_nu : Integrable (fun e ↦ 1 + (τ t).η e) ν :=
          (hgt'.2.2.2.2.2.2 1 one_pos).congr (.of_forall fun _ ↦ Real.rpow_one _)
        have h1_prod : Integrable (fun e ↦ 1 + (τ t).η e) (νc.prod νi) := by
          rw [show ν = (lam : ℝ≥0∞) • (νc.prod νi) from by ext A hA; simp [ν]] at h1_nu
          exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hlam.ne')
            ENNReal.coe_ne_top).mp h1_nu
        exact ((integrable_const (1 : ℝ)).add h1_prod).mono'
          (τ t).η_meas.norm.aestronglyMeasurable
          (hge_nu.mono fun e he ↦ by
            rw [Real.norm_eq_abs, abs_abs, abs_le]; dsimp only [Pi.add_apply]
            exact ⟨by linarith, by linarith⟩)
      have hm_lo : MeasurableSet {e : Ec × Ei |
          ∀ φ ∈ barPhi t ((τ t).ζ e), δ_t ≤ 1 + φ * (τ t).η e} := by
        have heq_s : {e : Ec × Ei |
            ∀ φ ∈ barPhi t ((τ t).ζ e), δ_t ≤ 1 + φ * (τ t).η e} =
            {e | δ_t ≤ 1 + l t ((τ t).ζ e) * (τ t).η e ∧
              δ_t ≤ 1 + u t ((τ t).ζ e) * (τ t).η e} := by
          ext e; simp only [Set.mem_ofPred_eq]
          refine ⟨fun h ↦ ⟨h _ (hbar t _ ▸ ⟨le_rfl, hlu t _⟩),
            h _ (hbar t _ ▸ ⟨hlu t _, le_rfl⟩)⟩, fun ⟨h1, h2⟩ φ hφ ↦ ?_⟩
          obtain ⟨hφl, hφu⟩ := hbar t ((τ t).ζ e) ▸ hφ
          rcases le_total 0 ((τ t).η e) with hη0 | hη0
          · linarith [mul_le_mul_of_nonneg_right hφl hη0]
          · linarith [mul_le_mul_of_nonpos_right hφu hη0]
        rw [heq_s]
        have hl_t : Measurable fun e : Ec × Ei ↦ l t ((τ t).ζ e) :=
          hl_m.comp ((measurable_const : Measurable fun _ : Ec × Ei ↦ t).prodMk (τ t).ζ_meas)
        have hu_t : Measurable fun e : Ec × Ei ↦ u t ((τ t).ζ e) :=
          hu_m.comp ((measurable_const : Measurable fun _ : Ec × Ei ↦ t).prodMk (τ t).ζ_meas)
        exact (measurableSet_le measurable_const (measurable_const.add
          (hl_t.mul (τ t).η_meas))).inter
          (measurableSet_le measurable_const (measurable_const.add (hu_t.mul (τ t).η_meas)))
      have hae_slice_lo := (Measure.ae_prod_iff_ae_ae hm_lo).mp hae_lo
      filter_upwards [hη_int_prod.prod_right_ae, hae_slice_lo] with ec hec_int hec_lo
      let bound (ei : Ei) : ℝ := |Real.log δ_t| + c₀⁻¹ * |(τ t).η (ec, ei)|
      have hbound_int : Integrable bound νi :=
        (integrable_const _).add (hec_int.const_mul c₀⁻¹)
      let F (x : BoxType) (ei : Ei) : ℝ :=
        Real.log (1 + liftX x t ((τ t).ζ (ec, ei)) * (τ t).η (ec, ei))
      have hF_meas (x : BoxType) (hx : x ∈ KBox) : AEStronglyMeasurable (F x) νi := by
        have hπ_m := ((isSignalDrivenMFStrategy_iff barPhi _).mp (hlift_sig x hx)).1
        have hm_ei : Measurable (F x) :=
          Real.measurable_log.comp (measurable_const.add
            ((hπ_m.comp ((measurable_const : Measurable fun _ : Ei ↦ t).prodMk
              ((τ t).ζ_meas.comp ((measurable_const : Measurable fun _ : Ei ↦ ec).prodMk
                measurable_id)))).mul
              ((τ t).η_meas.comp ((measurable_const : Measurable fun _ : Ei ↦ ec).prodMk
                measurable_id))))
        exact hm_ei.aestronglyMeasurable
      have hF_bd (x : BoxType) (hx : x ∈ KBox) : ∀ᵐ ei ∂νi, ‖F x ei‖ ≤ bound ei := by
        have hπ_mem := ((isSignalDrivenMFStrategy_iff barPhi _).mp (hlift_sig x hx)).2
        filter_upwards [hec_lo] with ei hei
        have hlo_ei : δ_t ≤ 1 + liftX x t ((τ t).ζ (ec, ei)) * (τ t).η (ec, ei) :=
          hei _ (hπ_mem t ((τ t).ζ (ec, ei)))
        have hpos_ei : 0 < 1 + liftX x t ((τ t).ζ (ec, ei)) * (τ t).η (ec, ei) :=
          hδ_pos.trans_le hlo_ei
        have hφ_abs : |liftX x t ((τ t).ζ (ec, ei))| ≤ c₀⁻¹ :=
          abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos hgt'.2.2.2.2.2.1
            (hπ_mem t ((τ t).ζ (ec, ei)))
        have hub_ei : Real.log (1 + liftX x t ((τ t).ζ (ec, ei)) * (τ t).η (ec, ei)) ≤
            c₀⁻¹ * |(τ t).η (ec, ei)| :=
          (Real.log_le_sub_one_of_pos hpos_ei).trans (by
            rw [add_sub_cancel_left]
            exact (le_abs_self _).trans ((abs_mul _ _).le.trans
              (mul_le_mul_of_nonneg_right hφ_abs (abs_nonneg _))))
        have hlb_ei : Real.log δ_t ≤
            Real.log (1 + liftX x t ((τ t).ζ (ec, ei)) * (τ t).η (ec, ei)) :=
          Real.log_le_log hδ_pos hlo_ei
        dsimp only [F, bound]; rw [Real.norm_eq_abs, abs_le]
        have hnn_r : 0 ≤ c₀⁻¹ * |(τ t).η (ec, ei)| := by positivity
        exact ⟨by linarith [neg_abs_le (Real.log δ_t)], by linarith [abs_nonneg (Real.log δ_t)]⟩
      have hF_cont : ∀ᵐ ei ∂νi, ContinuousOn (fun x ↦ F x ei) KBox := by
        filter_upwards [hec_lo] with ei hei
        have hz_dom : (τ t).ζ (ec, ei) ∈ sigDom t := Or.inr ⟨(ec, ei), rfl⟩
        have h_eval : Continuous fun x : BoxType ↦
            1 + liftX x t ((τ t).ζ (ec, ei)) * (τ t).η (ec, ei) := by
          let t_sub : ↥S_good := ⟨t, ht⟩
          let z_sub : ↥(sigDom t_sub.1) := ⟨(τ t).ζ (ec, ei), hz_dom⟩
          have ht_cont : Continuous fun x : BoxType ↦ x t_sub :=
            continuous_apply (A := fun s : ↥S_good ↦ ↥(sigDom s.1) → ℝ) t_sub
          have hz_cont : Continuous fun f : ↥(sigDom t_sub.1) → ℝ ↦ f z_sub :=
            continuous_apply z_sub
          have heq_ev : (fun x : BoxType ↦ 1 + liftX x t ((τ t).ζ (ec, ei)) * (τ t).η (ec, ei)) =
              fun x ↦ 1 + x t_sub z_sub * (τ t).η (ec, ei) := by
            ext x; simp [liftX, ht, hz_dom, t_sub, z_sub]
          rw [heq_ev]
          exact continuous_const.add ((hz_cont.comp ht_cont).mul continuous_const)
        refine ContinuousOn.log h_eval.continuousOn fun x hx ↦ ?_
        have hπ_mem := ((isSignalDrivenMFStrategy_iff barPhi _).mp (hlift_sig x hx)).2
        exact (hδ_pos.trans_le (hei _ (hπ_mem t ((τ t).ζ (ec, ei))))).ne'
      exact ⟨fun x hx ↦ hbound_int.mono' (hF_meas x hx) (hF_bd x hx),
        continuousOn_integral_of_dominated hF_meas hbound_int hF_bd hF_cont⟩
    filter_upwards [(ae_ball_iff S_good.countable_toSet).mpr ht_ec_cont] with ec hec
    have heq_on : Set.EqOn (fun x : BoxType ↦ mfMeanJump 𝕋 νi τ (liftX x) ec)
        (fun x ↦ Real.exp (∑ t ∈ S_good, 𝕋.real {t} *
          ∫ ei : Ei, Real.log (1 + liftX x t ((τ t).ζ (ec, ei)) * (τ t).η (ec, ei)) ∂νi))
        KBox := by
      intro x hx; dsimp only
      rw [mfMeanJump_def, prod_integral_eq_sum_of_compl_null hSgood_null
        (fun t ht ↦ (hec t ht).1 x hx)]
    exact (Real.continuous_exp.comp_continuousOn (continuousOn_sum_finset S_good fun t ht ↦
      continuousOn_const.mul (hec t ht).2)).congr heq_on
  -- Upgrade `mc` bounds on `KBox` via countable dense subset `D ⊆ ↥KBox` + `hmc_cont`.
  obtain ⟨c_lo, hc_lo, hlow⟩ := mf_tools_meanJump_lower hlam hadm haFin hbFin haInf hbInf
  obtain ⟨f_c, hf_m, hf_ge1, hf_int, hmaj⟩ :=
    mf_tools_meanJump_majorant hlam hadm haFin hbFin haInf hbInf
  have hmc_meas (x : BoxType) (hx : x ∈ KBox) :
      AEMeasurable (mfMeanJump 𝕋 νi τ (liftX x)) νc :=
    (measurable_mfMeanJump 𝕋 νi τ hη hζ ((isSignalDrivenMFStrategy_iff _ _).mp
      (hlift_sig x hx)).1).aemeasurable
  have hmc_bdd : ∀ᵐ ec ∂νc, ∀ x ∈ KBox,
      c_lo ≤ mfMeanJump 𝕋 νi τ (liftX x) ec ∧ mfMeanJump 𝕋 νi τ (liftX x) ec ≤ f_c ec := by
    let _ : Nonempty ↥KBox := hK_ne.to_subtype
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ↥KBox
    have hD_ae : ∀ᵐ ec ∂νc, ∀ d ∈ D,
        c_lo ≤ mfMeanJump 𝕋 νi τ (liftX d.1) ec ∧ mfMeanJump 𝕋 νi τ (liftX d.1) ec ≤ f_c ec :=
      (ae_ball_iff hD_cnt).mpr fun d _ ↦
        (hlow (liftX d.1) (hlift_sig d.1 d.2)).2.and (hmaj (liftX d.1) (hlift_sig d.1 d.2))
    filter_upwards [hmc_cont, hD_ae] with ec hcont_ec hD_ec x hx
    have hcont_sub : Continuous (fun y : ↥KBox ↦ mfMeanJump 𝕋 νi τ (liftX y.1) ec) :=
      continuousOn_iff_continuous_domRestrict.mp hcont_ec
    have hsub : D ⊆ (fun y : ↥KBox ↦ mfMeanJump 𝕋 νi τ (liftX y.1) ec) ⁻¹'
        Set.Icc c_lo (f_c ec) := fun d hd ↦ hD_ec d hd
    have hcl := hD_dense.closure_eq ▸
      closure_minimal hsub (isClosed_Icc.preimage hcont_sub)
    exact hcl (Set.mem_univ (⟨x, hx⟩ : ↥KBox))
  -- Define and apply Schauder's fixed-point theorem to `mfNashMap : BoxType → BoxType`.
  let mfNashMap (x : BoxType) : BoxType := fun t z ↦
    if z.1 = 0 then mfEnvBestResponseZero ν τ (mfMeanCommonVol 𝕋 τ (liftX x))
      (mfMeanJump 𝕋 νi τ (liftX x)) barPhi t.1
    else mfEnvBestResponseNonzero ν τ hη hζ (mfMeanJump 𝕋 νi τ (liftX x)) barPhi t.1 z.1
  have hmaps : Set.MapsTo mfNashMap KBox KBox := by
    intro x hx t _ z _
    have hgt := hgood t.1 (Finset.mem_filter.mp t.2).2.2
    have hbd_x : ∀ᵐ ec ∂νc,
        c_lo ≤ mfMeanJump 𝕋 νi τ (liftX x) ec ∧ mfMeanJump 𝕋 νi τ (liftX x) ec ≤ f_c ec :=
      hmc_bdd.mono fun ec hec ↦ hec x hx
    dsimp only [mfNashMap]
    split_ifs with hz0
    · exact hz0 ▸ mfEnvBestResponseZero_mem (𝕋 := 𝕋) hc₀_pos hgt haFin hbFin haInf hbInf
        hc_lo hf_m hf_ge1 hf_int _ (hmc_meas x hx) hbd_x
    · exact mfEnvBestResponseNonzero_mem (𝕋 := 𝕋) hc₀_pos hgt haFin hbFin haInf hbInf
        hc_lo hf_m hf_ge1 hf_int z.1 (hmc_meas x hx) hbd_x
  have hcont_map : ContinuousOn mfNashMap KBox := by
    refine continuousOn_pi.mpr fun t ↦ continuousOn_pi.mpr fun z ↦ ?_
    have hgt := hgood t.1 (Finset.mem_filter.mp t.2).2.2
    by_cases hz0 : z.1 = 0
    · have heq : (fun x : BoxType ↦ mfNashMap x t z) = fun x ↦
          mfEnvBestResponseZero ν τ (mfMeanCommonVol 𝕋 τ (liftX x))
            (mfMeanJump 𝕋 νi τ (liftX x)) barPhi t.1 := by ext x; simp [mfNashMap, hz0]
      rw [heq]
      exact continuousOn_mfEnvBestResponseZero (𝕋 := 𝕋) hc₀_pos hgt haFin hbFin haInf hbInf
        hc_lo hf_m hf_ge1 hf_int hm0_cont hmc_meas hmc_cont hmc_bdd
    · have heq : (fun x : BoxType ↦ mfNashMap x t z) = fun x ↦
          mfEnvBestResponseNonzero ν τ hη hζ (mfMeanJump 𝕋 νi τ (liftX x)) barPhi t.1 z.1 := by
        ext x; simp [mfNashMap, hz0]
      rw [heq]
      exact continuousOn_mfEnvBestResponseNonzero (𝕋 := 𝕋) hc₀_pos hgt haFin hbFin haInf hbInf
        hc_lo hf_m hf_ge1 hf_int hz0 hmc_meas hmc_cont hmc_bdd
  let γ : C(↥KBox, ↥KBox) :=
    ⟨hmaps.restrict mfNashMap KBox KBox,
      (continuousOn_iff_continuous_domRestrict.mp hcont_map).subtype_mk _⟩
  obtain ⟨x_star, hx_fix⟩ :=
    schauderFixedPoint_compactConvex hK_comp hK_conv hK_ne γ
  have hx_eq : mfNashMap x_star.1 = x_star.1 := congrArg Subtype.val hx_fix
  let π_star : T → ℝ → ℝ := liftX x_star.1
  have hπ_star_sig : IsSignalDrivenMFStrategy barPhi π_star := hlift_sig x_star.1 x_star.2
  have hπ_star_br : ∀ t ∈ S_good, π_star t = mfBestResponse 𝕋 ν νi τ hη hζ barPhi l π_star t := by
    intro t ht; ext w
    by_cases hw0 : w = 0
    · subst hw0
      have h0 : (0 : ℝ) ∈ sigDom t := Set.mem_insert 0 _
      have hpt := congrFun (congrFun hx_eq ⟨t, ht⟩) ⟨0, h0⟩
      simp only [mfNashMap, ↓reduceIte] at hpt
      simp only [π_star, liftX, ht, h0, ↓reduceDIte, mfBestResponse_apply, mfEnvBestResponse_apply,
        ↓reduceIte, hpt.symm]
    · by_cases hw_rg : w ∈ Set.range (τ t).ζ
      · have hw_dom : w ∈ sigDom t := Set.mem_insert_of_mem 0 hw_rg
        have hpt := congrFun (congrFun hx_eq ⟨t, ht⟩) ⟨w, hw_dom⟩
        simp only [mfNashMap, hw0, ↓reduceIte] at hpt
        simp only [π_star, liftX, ht, hw_dom, ↓reduceDIte, mfBestResponse_apply,
          mfEnvBestResponse_apply, hw0, hw_rg, ↓reduceIte, hpt.symm]
      · have hw_ndom : w ∉ sigDom t := fun h ↦ h.elim hw0 hw_rg
        simp [π_star, liftX, ht, hw_ndom, mfBestResponse_apply, mfEnvBestResponse_apply, hw0,
          hw_rg]
  obtain ⟨π_opt, hπ_opt_sig, hπ_opt_ae, _, _, h_opt_all, _⟩ :=
    mfBestResponse_isOptimal_of_hasFiniteMeasureSupport hfin hlam hDrv hτ hadm
      haFin_m hbFin_m haFin hbFin haInf hbInf hπ_star_sig T_hor
  have hπ_eq_opt_ae : ∀ᵐ t ∂𝕋, π_star t = π_opt t := by
    have hSgood_ae : ∀ᵐ t ∂𝕋, t ∈ S_good := by
      have : ∀ᵐ t ∂𝕋, t ∈ (S_good : Set T) := by rw [ae_iff]; exact hSgood_null
      exact this.mono fun _ h ↦ Finset.mem_coe.mp h
    filter_upwards [hSgood_ae, hπ_opt_ae] with t ht hopt
    exact (hπ_star_br t ht).trans hopt.symm
  let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
  let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
  let mF0 : MeasurableSpace (T × Ω) :=
    (mfCommonFiltration P (B true) N (hDrv.isFilteredIndepPreBrownian.2.2.1 true)
      (fun s A hA ↦ hDrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
        (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
        (Set.prod_mono_right (Set.subset_univ _))) T_hor).comap (Prod.snd : T × Ω → Ω)
  have hobj_star_eq_opt :
      mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_star)
        (mfSignalDrivenLift T Ω π_star) =
      mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_opt)
        (mfSignalDrivenLift T Ω π_star) := by
    have h1 := (mfRelUtility_integrable_and_integral_eq hlam hDrv hτ hadm
      (integrable_relUtilityReal_x0_of_hasFiniteMeasureSupport hfin hτ)
      haFin hbFin haInf hbInf hπ_star_sig (hπ_star_sig.isAdmissibleMFStrategy_lift ℱ T_hor)).2
    have h2 := (mfRelUtility_integrable_and_integral_eq hlam hDrv hτ hadm
      (integrable_relUtilityReal_x0_of_hasFiniteMeasureSupport hfin hτ)
      haFin hbFin haInf hbInf hπ_star_sig (hπ_opt_sig.isAdmissibleMFStrategy_lift ℱ T_hor)).2
    have hcond_eq := mfGeometricMeanWealth_eq_exp_condExp_log hlam hDrv T_hor τ hτ hadm
      haFin hbFin haInf hbInf hπ_star_sig T_hor le_rfl
    have hae_u (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) :
        (fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
          (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
          (mfCondGeomMeanWealth 𝕋 P mF0 hW hW0 N τ (mfSignalDrivenLift T Ω π_star) T_hor p))
          =ᵐ[𝕋.prod P]
        fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
          (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
          (mfGeometricMeanWealth 𝕋 νi τ (B true) N π_star T_hor p.2) :=
      hcond_eq.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
    rw [mfObjective_def, integral_congr_ae (hae_u _), h1,
      mfObjective_def, integral_congr_ae (hae_u _), h2]
    refine integral_congr_ae (hπ_eq_opt_ae.mono fun t ht ↦ ?_)
    dsimp only
    have hsl : mfSliceStrategy (mfSignalDrivenLift T Ω π_star) t =
        mfSliceStrategy (mfSignalDrivenLift T Ω π_opt) t := by
      ext q; simp [mfSliceStrategy_apply, mfSignalDrivenLift_apply, ht]
    rw [hsl]
  refine ⟨π_star, (isSignalDrivenMFEquilibrium_iff _ _ _ _ _ _ _ _ _ _).mpr
    ⟨hπ_star_sig, (isMFEquilibrium_iff _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hπ_star_sig.isAdmissibleMFStrategy_lift ℱ T_hor, fun φ_hat hφ ↦ ?_⟩⟩⟩
  rw [hobj_star_eq_opt]
  exact (h_opt_all φ_hat hφ).2

end FiniteTypeEquilibrium

end Papers.arxiv_2503_16039

end
