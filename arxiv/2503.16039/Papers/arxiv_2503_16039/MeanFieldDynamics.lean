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

public import Papers.arxiv_2503_16039.MeanFieldSetup

import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.Process.Stopping

/-!
# Mean-Field Filtrations, Representative Wealth, Uniform Jump Bounds, and Equilibria

Section 3.1 of arXiv:2503.16039v4 (Bank & Sedrakjan):
lifted filtrations `mfFullFiltration` and common-noise filtration `mfCommonFiltration`,
representative strategies `IsAdmissibleMFStrategy` and `IsSignalDrivenMFStrategy`
(`Definition 3.5`), representative wealth `mfWealth`
(`main.tex` L778–797; see `MeanFieldAdmissibility` for `Proposition 3.3`), uniform lower and
portfolio bounds (`Lemma 3.4`, `main.tex` L802–813), geometric
mean wealth functionals (`mfMeanX0`, `mfMeanDrift`, `mfMeanCommonVol`, `mfMeanJump`,
`mfGeometricMeanWealth`, `mfCondGeomMeanWealth`), and mean-field equilibrium (`Definition 3.7`,
`main.tex` L888–894).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

open scoped Papers.arxiv_2503_16039

/-! ### 1. Accessors for `HasMeanFieldDrivers` -/

section DriverAccessors

theorem HasMeanFieldDrivers.isProbabilityMeasure {Ω Ec Ei : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))} {ν : Measure (Ec × Ei)}
    (h : HasMeanFieldDrivers P ℱ B N ν) : IsProbabilityMeasure P :=
  (hasMeanFieldDrivers_iff P ℱ B N ν).mp h |>.1

theorem HasMeanFieldDrivers.satisfiesStandardHypotheses {Ω Ec Ei : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))} {ν : Measure (Ec × Ei)}
    (h : HasMeanFieldDrivers P ℱ B N ν) : ℱ.SatisfiesStandardHypotheses P :=
  (hasMeanFieldDrivers_iff P ℱ B N ν).mp h |>.2.1

theorem HasMeanFieldDrivers.isFilteredIndepPreBrownian {Ω Ec Ei : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))} {ν : Measure (Ec × Ei)}
    (h : HasMeanFieldDrivers P ℱ B N ν) : IsFilteredIndepPreBrownian ℱ B P :=
  (hasMeanFieldDrivers_iff P ℱ B N ν).mp h |>.2.2.1

theorem HasMeanFieldDrivers.ae_continuous {Ω Ec Ei : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))} {ν : Measure (Ec × Ei)}
    (h : HasMeanFieldDrivers P ℱ B N ν) : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) :=
  (hasMeanFieldDrivers_iff P ℱ B N ν).mp h |>.2.2.2.1

theorem HasMeanFieldDrivers.isPoissonRandomMeasure {Ω Ec Ei : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))} {ν : Measure (Ec × Ei)}
    (h : HasMeanFieldDrivers P ℱ B N ν) : IsPoissonRandomMeasure P N (nnvolume.prod ν) :=
  (hasMeanFieldDrivers_iff P ℱ B N ν).mp h |>.2.2.2.2.1

theorem HasMeanFieldDrivers.measurable_N_Ioc {Ω Ec Ei : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))} {ν : Measure (Ec × Ei)}
    (h : HasMeanFieldDrivers P ℱ B N ν) :
    ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × (Ec × Ei)), MeasurableSet A →
      A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A) :=
  (hasMeanFieldDrivers_iff P ℱ B N ν).mp h |>.2.2.2.2.2.1

theorem HasMeanFieldDrivers.indep_N_restrict {Ω Ec Ei : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))} {ν : Measure (Ec × Ei)}
    (h : HasMeanFieldDrivers P ℱ B N ν) :
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
        inferInstance) (ℱ s) P :=
  (hasMeanFieldDrivers_iff P ℱ B N ν).mp h |>.2.2.2.2.2.2.1

theorem HasMeanFieldDrivers.indepFun_BN {Ω Ec Ei : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))} {ν : Measure (Ec × Ei)}
    (h : HasMeanFieldDrivers P ℱ B N ν) : IndepFun (fun ω k t ↦ B k t ω) N P :=
  (hasMeanFieldDrivers_iff P ℱ B N ν).mp h |>.2.2.2.2.2.2.2.1

theorem HasMeanFieldDrivers.indep_sup_BN_restrict {Ω Ec Ei : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))} {ν : Measure (Ec × Ei)}
    (h : HasMeanFieldDrivers P ℱ B N ν) :
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
        (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
          inferInstance)) (ℱ s) P :=
  (hasMeanFieldDrivers_iff P ℱ B N ν).mp h |>.2.2.2.2.2.2.2.2

end DriverAccessors

/-! ### 2. Lifted Filtration, Representative Strategies, and Representative Wealth -/

/-- Lifted full filtration `\bar{\mathcal{F}}_s = \mathcal{T} \otimes \mathcal{F}_s` on `T × Ω`
(`main.tex` L667–670). -/
def mfFullFiltration {T Ω : Type*} (mT : MeasurableSpace T) {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : Filtration ℝ≥0 (mT.prod mΩ) where
  seq s := mT.prod (ℱ s)
  mono' _ _ hst := MeasurableSpace.prod_mono le_rfl (ℱ.mono hst)
  le' s := MeasurableSpace.prod_mono le_rfl (ℱ.le s)

@[simp]
theorem mfFullFiltration_apply {T Ω : Type*} (mT : MeasurableSpace T) {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) : mfFullFiltration mT ℱ s = mT.prod (ℱ s) := by
  rfl

/-- Canonical lift `(s, (t, ω)) ↦ W s ω` of a process `W` on `Ω` to `T × Ω` (`main.tex` L657). -/
def mfLiftProcess (T : Type*) {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (p : T × Ω) : ℝ := W s p.2

@[simp]
theorem mfLiftProcess_apply (T : Type*) {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (p : T × Ω) :
    mfLiftProcess T W s p = W s p.2 := by rfl

/-- Lifting a filtered pre-Brownian motion `W` on `(Ω, ℱ, P)` to `(T × Ω, mfFullFiltration mT ℱ,
𝕋.prod P)` preserves `IsFilteredPreBrownianReal` whenever `𝕋` is a probability measure. -/
theorem mfLiftIsFilteredPreBrownianReal {T Ω : Type*} [mT : MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredPreBrownianReal (mfFullFiltration mT ℱ) (mfLiftProcess T W) (𝕋.prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmp := measurePreserving_snd (μ := 𝕋) (ν := P)
  refine MeasureTheory.Adapted.isFilteredPreBrownianReal
    (fun s ↦ (hW.adapted s).comp measurable_snd)
    (hmp.quasiMeasurePreserving.ae hW.eval_zero_ae_eq_zero)
    (fun s t hst ↦ (hW.hasLaw_sub_of_le hst).comp hmp.hasLaw)
    (fun s t hst ↦ ?_)
  rw [Indep_iff]; rintro A C ⟨B, hB, rfl⟩ hC
  let B' : Set Ω := (W t - W s) ⁻¹' B
  have hB' : MeasurableSet B' :=
    ((hW.adapted t |>.mono (ℱ.le t) le_rfl).sub (hW.adapted s |>.mono (ℱ.le s) le_rfl)) hB
  have hC' : MeasurableSet C := (mfFullFiltration mT ℱ).le s C hC
  have hpre : (mfLiftProcess T W t - mfLiftProcess T W s) ⁻¹' B = Prod.snd ⁻¹' B' := by
    ext ⟨t₀, ω⟩; simp [B', mfLiftProcess]
  rw [hpre, Measure.prod_apply ((measurable_snd hB').inter hC'), Measure.prod_apply hC',
    hmp.measure_preimage hB'.nullMeasurableSet]
  have h_slice (t₀ : T) :
      P (Prod.mk t₀ ⁻¹' (Prod.snd ⁻¹' B' ∩ C)) = P B' * P (Prod.mk t₀ ⁻¹' C) := by
    have heq : Prod.mk t₀ ⁻¹' (Prod.snd ⁻¹' B' ∩ C) = B' ∩ Prod.mk t₀ ⁻¹' C := by ext ω; simp
    rw [heq]; exact (Indep_iff _ _ P).mp (hW.indep_sub hst) B' (Prod.mk t₀ ⁻¹' C) ⟨B, hB, rfl⟩
      (@measurable_prodMk_left T Ω mT (ℱ s) t₀ C hC)
  simp_rw [h_slice]
  have hm_fun : Measurable[mT] (fun t₀ : T ↦ P (Prod.mk t₀ ⁻¹' C)) := by
    have heq : (fun t₀ : T ↦ P (Prod.mk t₀ ⁻¹' C)) =
        fun t₀ : T ↦ ∫⁻ ω : Ω, C.indicator (fun _ ↦ 1) (t₀, ω) ∂P := by
      ext t₀; rw [← lintegral_indicator_one (measurable_prodMk_left hC')]; rfl
    rw [heq]; exact (measurable_const.indicator hC').lintegral_prod_right'
  exact lintegral_const_mul _ hm_fun

/-- Admissible strategy set `\bar{\mathcal{A}}` for the representative investor (`main.tex`
L784–787), keeping the default stock weight `φ_hat ((s, p), 0)` in `barPhi p.1 0` for all `s`
so `localItoIntegral` is well-defined on `[0, ∞)` without altering wealth on `[0, T_hor]`. -/
def IsAdmissibleMFStrategy {T Ω : Type*} [mT : MeasurableSpace T] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T_hor : ℝ≥0) (barPhi : T → ℝ → Set ℝ)
    (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) : Prop :=
  Measurable[(mfFullFiltration mT ℱ).predictable.prod inferInstance] φ_hat ∧
    (∀ s ≤ T_hor, ∀ p : T × Ω, ∀ z : ℝ, φ_hat ((s, p), z) ∈ barPhi p.1 z) ∧
    (∀ s : ℝ≥0, ∀ p : T × Ω, φ_hat ((s, p), 0) ∈ barPhi p.1 0)

@[simp]
theorem isAdmissibleMFStrategy_iff {T Ω : Type*} [mT : MeasurableSpace T] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T_hor : ℝ≥0) (barPhi : T → ℝ → Set ℝ)
    (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) :
    IsAdmissibleMFStrategy ℱ T_hor barPhi φ_hat ↔
      Measurable[(mfFullFiltration mT ℱ).predictable.prod inferInstance] φ_hat ∧
        (∀ s ≤ T_hor, ∀ p : T × Ω, ∀ z : ℝ, φ_hat ((s, p), z) ∈ barPhi p.1 z) ∧
        (∀ s : ℝ≥0, ∀ p : T × Ω, φ_hat ((s, p), 0) ∈ barPhi p.1 0) := Iff.rfl

/-- Signal-driven admissible strategy set `\bar{\mathcal{A}}_{\mathrm{sig}}`
(`Definition 3.5`, `main.tex` L817–825). -/
def IsSignalDrivenMFStrategy {T : Type*} [MeasurableSpace T] (barPhi : T → ℝ → Set ℝ)
    (π : T → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry π) ∧ ∀ t z, π t z ∈ barPhi t z

@[simp]
theorem isSignalDrivenMFStrategy_iff {T : Type*} [MeasurableSpace T] (barPhi : T → ℝ → Set ℝ)
    (π : T → ℝ → ℝ) :
    IsSignalDrivenMFStrategy barPhi π ↔
      Measurable (Function.uncurry π) ∧ ∀ t z, π t z ∈ barPhi t z := Iff.rfl

/-- Canonical `(\bar{\mathcal{F}}.\mathrm{predictable} \otimes \mathcal{B}(\mathbb{R}))`-measurable
lift `((s, (t, ω)), z) ↦ π t z` of a type-dependent signal-driven rule `π : T → ℝ → ℝ`. -/
def mfSignalDrivenLift (T Ω : Type*) (π : T → ℝ → ℝ) : (ℝ≥0 × (T × Ω)) × ℝ → ℝ :=
  fun q ↦ π q.1.2.1 q.2

@[simp]
theorem mfSignalDrivenLift_apply (T Ω : Type*) (π : T → ℝ → ℝ) (q : (ℝ≥0 × (T × Ω)) × ℝ) :
    mfSignalDrivenLift T Ω π q = π q.1.2.1 q.2 := by rfl

theorem measurable_mfSignalDrivenLift {T Ω : Type*} [mT : MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) {π : T → ℝ → ℝ}
    (hπ : Measurable (Function.uncurry π)) :
    Measurable[(mfFullFiltration mT ℱ).predictable.prod inferInstance]
      (mfSignalDrivenLift T Ω π) := by
  have h1 : @Measurable (ℝ≥0 × (T × Ω)) T (mfFullFiltration mT ℱ).predictable mT
      (fun u ↦ u.2.1) := by
    intro A hA
    have heq : (fun u : ℝ≥0 × (T × Ω) ↦ u.2.1) ⁻¹' A =
        ({0} ×ˢ (A ×ˢ Set.univ)) ∪ ⋃ n : ℕ, Set.Ioc 0 (n : ℝ≥0) ×ˢ (A ×ˢ Set.univ) := by
      ext ⟨s, t, ω⟩; simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, and_true, Set.mem_iUnion, Set.mem_Ioc]
      refine ⟨fun ht ↦ ?_, fun h ↦ by rcases h with ⟨_, ht⟩ | ⟨_, _, ht⟩ <;> exact ht⟩
      by_cases hs : s = 0
      · exact Or.inl ⟨hs, ht⟩
      · obtain ⟨n, hn⟩ := exists_nat_ge (s : ℝ)
        exact Or.inr ⟨n, ⟨pos_iff_ne_zero.mpr hs, by exact_mod_cast hn⟩, ht⟩
    rw [heq]; refine (measurableSet_predictable_singleton_bot_prod
      (hA.prod (@MeasurableSet.univ Ω (ℱ 0)))).union (MeasurableSet.iUnion fun n ↦ ?_)
    exact measurableSet_predictable_Ioc_prod 0 (n : ℝ≥0) (hA.prod (@MeasurableSet.univ Ω (ℱ 0)))
  exact hπ.comp ((h1.comp measurable_fst).prodMk measurable_snd)

theorem IsSignalDrivenMFStrategy.isAdmissibleMFStrategy_lift {T Ω : Type*} [MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (T_hor : ℝ≥0) {barPhi : T → ℝ → Set ℝ}
    {π : T → ℝ → ℝ} (hπ : IsSignalDrivenMFStrategy barPhi π) :
    IsAdmissibleMFStrategy ℱ T_hor barPhi (mfSignalDrivenLift T Ω π) :=
  ⟨measurable_mfSignalDrivenLift ℱ hπ.1, fun _ _ p z ↦ hπ.2 p.1 z, fun _ p ↦ hπ.2 p.1 0⟩

/-- Representative investor's wealth process `X^{\hat{\phi}}_t(t₀, ω)` solving
`\eqref{eq:mean_field_wealth}` (`main.tex` L792–797) on `T × Ω`. -/
def mfWealth {T Ω E : Type*} [mT : MeasurableSpace T] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (τ : T → InvestorType E)
    (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) (t : ℝ≥0) (p : T × Ω) : ℝ :=
  (τ p.1).x₀ *
    Real.exp (∫ s in Set.Ioc 0 t,
      ((τ p.1).r + φ_hat ((s, p), 0) * ((τ p.1).κ - (τ p.1).r)) ∂nnvolume) *
    (mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW).stochasticExp
      (fun s p' ↦ (τ p'.1).σ * φ_hat ((s, p'), 0)) t p *
    (mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW0).stochasticExp
      (fun s p' ↦ (τ p'.1).σ₀ * φ_hat ((s, p'), 0)) t p *
    Real.exp (∫ q in Set.Ioc 0 t ×ˢ Set.univ,
      Real.log (1 + φ_hat ((q.1, p), (τ p.1).ζ q.2) * (τ p.1).η q.2) ∂(N p.2))

theorem mfWealth_def {T Ω E : Type*} [mT : MeasurableSpace T] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (τ : T → InvestorType E)
    (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) (t : ℝ≥0) (p : T × Ω) :
    mfWealth 𝕋 hW hW0 N τ φ_hat t p =
      (τ p.1).x₀ *
        Real.exp (∫ s in Set.Ioc 0 t,
          ((τ p.1).r + φ_hat ((s, p), 0) * ((τ p.1).κ - (τ p.1).r)) ∂nnvolume) *
        (mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW).stochasticExp
          (fun s p' ↦ (τ p'.1).σ * φ_hat ((s, p'), 0)) t p *
        (mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW0).stochasticExp
          (fun s p' ↦ (τ p'.1).σ₀ * φ_hat ((s, p'), 0)) t p *
        Real.exp (∫ q in Set.Ioc 0 t ×ˢ Set.univ,
          Real.log (1 + φ_hat ((q.1, p), (τ p.1).ζ q.2) * (τ p.1).η q.2) ∂(N p.2)) := by
  rfl

/-- Unconditional strict positivity of `mfWealth` from positivity of initial wealth and
exponentials (see `MeanFieldAdmissibility.mfWealth_pos_of_admissible` for `Proposition 3.3`,
`main.tex` L790–799). -/
theorem mfWealth_pos_of_pos_exp {T Ω E : Type*} [mT : MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (τ : T → InvestorType E)
    (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) (t : ℝ≥0) (p : T × Ω) :
    0 < mfWealth 𝕋 hW hW0 N τ φ_hat t p := by
  rw [mfWealth_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos (τ p.1).x₀_pos (Real.exp_pos _))
    ((mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW).stochasticExp_pos _ t p))
    ((mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW0).stochasticExp_pos _ t p))
    (Real.exp_pos _)

/-! ### 3. Uniform Jump-Return Lower Bounds and Strategy Magnitude Bounds -/

theorem jump_return_pointwise_lower_of_mem_Icc {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (η ζ : E → ℝ) (K : ℝ → Measure E)
    {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) {z y x : ℝ}
    (hy_low : etaUnder ν η ζ K z ≤ (y : EReal))
    (hy_high : (y : EReal) ≤ etaOver ν η ζ K z)
    (hx : x ∈ Set.Icc (-(1 - a) * erealInvReal (etaOver ν η ζ K z))
      (-(1 - b) * erealInvReal (etaUnder ν η ζ K z))) :
    min a b ≤ 1 + x * y := by
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  obtain ⟨hφl, hφu⟩ := hx
  rcases lt_trichotomy 0 y with hy_pos | rfl | hy_neg
  · have h_over_pos : 0 < etaOver ν η ζ K z :=
      lt_of_lt_of_le (EReal.coe_pos.mpr hy_pos) hy_high
    by_cases htop : etaOver ν η ζ K z = ⊤
    · have hxl : 0 ≤ x := by simpa [htop] using hφl
      calc min a b ≤ 1 := (min_le_left a b).trans ha1
        _ ≤ 1 + x * y := le_add_of_nonneg_right (mul_nonneg hxl hy_pos.le)
    · induction ho : etaOver ν η ζ K z using EReal.rec with
      | bot => rw [ho] at h_over_pos; exact absurd h_over_pos (not_lt_of_ge bot_le)
      | top => exact absurd ho htop
      | coe u_r =>
        rw [ho] at h_over_pos hy_high hφl
        have hu_pos : 0 < u_r := EReal.coe_pos.mp h_over_pos
        have hyu : y ≤ u_r := EReal.coe_le_coe_iff.mp hy_high
        simp only [erealInvReal_coe] at hφl
        have hmul : -(1 - a) ≤ x * y := by
          have h1 : -(1 - a) = (-(1 - a) * u_r⁻¹) * u_r := by field_simp [hu_pos.ne']
          by_cases hφ0 : 0 ≤ x
          · nlinarith [mul_le_mul_of_nonneg_right hφl hu_pos.le,
              mul_le_mul_of_nonneg_left (hy_pos.le.trans hyu) hφ0]
          · push Not at hφ0; nlinarith [mul_nonpos_of_nonpos_of_nonneg hφ0.le hy_pos.le]
        calc min a b ≤ a := min_le_left a b
          _ = 1 + -(1 - a) := by ring
          _ ≤ 1 + x * y := add_le_add_right hmul 1
  · simp [(min_le_left a b).trans ha1]
  · have h_under_neg : etaUnder ν η ζ K z < 0 := lt_of_le_of_lt hy_low (EReal.coe_neg'.mpr hy_neg)
    by_cases hbot : etaUnder ν η ζ K z = ⊥
    · have hxu : x ≤ 0 := by simpa [hbot] using hφu
      calc min a b ≤ 1 := (min_le_left a b).trans ha1
        _ ≤ 1 + x * y := le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hxu hy_neg.le)
    · induction hu : etaUnder ν η ζ K z using EReal.rec with
      | bot => exact absurd hu hbot
      | top => rw [hu] at h_under_neg; exact absurd h_under_neg (not_lt_of_ge le_top)
      | coe l_r =>
        rw [hu] at h_under_neg hy_low hφu
        have hl_neg : l_r < 0 := EReal.coe_neg'.mp h_under_neg
        have hly : l_r ≤ y := EReal.coe_le_coe_iff.mp hy_low
        simp only [erealInvReal_coe] at hφu
        have hinv_pos : 0 < (-l_r)⁻¹ := inv_pos.mpr (neg_pos.mpr hl_neg)
        have hφ_le : x ≤ (1 - b) * (-l_r)⁻¹ := by
          have : -(1 - b) * l_r⁻¹ = (1 - b) * (-l_r)⁻¹ := by rw [inv_neg]; ring
          rwa [this] at hφu
        have hmul : -(1 - b) ≤ x * y := by
          by_cases hφ0 : x ≤ 0
          · nlinarith [mul_nonneg_of_nonpos_of_nonpos hφ0 hy_neg.le]
          · push Not at hφ0
            have h1 : x * (-y) ≤ (1 - b) * (-l_r)⁻¹ * (-l_r) :=
              mul_le_mul hφ_le (by linarith) (by linarith) (mul_nonneg h1b hinv_pos.le)
            have h2 : (1 - b) * (-l_r)⁻¹ * (-l_r) = 1 - b := by field_simp [hl_neg.ne]
            linarith
        calc min a b ≤ b := min_le_right a b
          _ = 1 + -(1 - b) := by ring
          _ ≤ 1 + x * y := add_le_add_right hmul 1

private lemma jump_return_lower_bound_of_mem_Icc {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsFiniteMeasure ν] {η ζ : E → ℝ} (hη : Measurable η) (hζ : Measurable ζ)
    {K : ℝ → Measure E} (hfin : (Set.range ζ).Finite)
    (hK : ∀ z ≠ 0, 0 < ν {e | ζ e = z} → K z = (ν {e | ζ e = z})⁻¹ • ν.restrict {e | ζ e = z})
    {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    {φ : ℝ → ℝ} (hφ : ∀ z, φ z ∈ Set.Icc (-(1 - a) * erealInvReal (etaOver ν η ζ K z))
      (-(1 - b) * erealInvReal (etaUnder ν η ζ K z))) :
    ∀ᵐ e ∂ν, min a b ≤ 1 + φ (ζ e) * η e := by
  have hpoint (z y : ℝ) (hy_low : etaUnder ν η ζ K z ≤ (y : EReal))
      (hy_high : (y : EReal) ≤ etaOver ν η ζ K z) : min a b ≤ 1 + φ z * y :=
    jump_return_pointwise_lower_of_mem_Icc ν η ζ K ha1 hb1 hy_low hy_high (hφ z)
  have h0_all : ∀ᵐ e ∂ν, ζ e = 0 → min a b ≤ 1 + φ (ζ e) * η e := by
    have hinf0 : ∀ᵐ e ∂(ν.restrict {e | ζ e = 0 ∧ η e ≠ 0}),
        etaUnder ν η ζ K 0 ≤ (η e : EReal) := by
      rw [etaUnder_zero, jumpEssInf_def]; exact ae_essInf_le (f := fun e ↦ (η e : EReal))
    have hsup0 : ∀ᵐ e ∂(ν.restrict {e | ζ e = 0 ∧ η e ≠ 0}),
        (η e : EReal) ≤ etaOver ν η ζ K 0 := by
      rw [etaOver_zero, jumpEssSup_def]; exact ae_le_essSup (f := fun e ↦ (η e : EReal))
    have hres := (ae_restrict_iff' ((hζ (measurableSet_singleton 0)).inter
      (hη (measurableSet_singleton 0).compl))).mp (hinf0.and hsup0)
    filter_upwards [hres] with e he hζ0
    by_cases hη0 : η e = 0
    · simp [hζ0, hη0, (min_le_left a b).trans ha1]
    · obtain ⟨hl, hu⟩ := he ⟨hζ0, hη0⟩; rw [hζ0]; exact hpoint 0 (η e) hl hu
  have h_atom (z : ℝ) (hz : z ≠ 0) : ∀ᵐ e ∂ν, ζ e = z → min a b ≤ 1 + φ (ζ e) * η e := by
    by_cases hpos : 0 < ν {e | ζ e = z}
    · have hand_inf : ∀ᵐ e ∂(K z), etaUnder ν η ζ K z ≤ (η e : EReal) := by
        rw [etaUnder_of_ne_zero _ _ _ _ hz, jumpEssInf_def]
        exact ae_essInf_le (f := fun e ↦ (η e : EReal))
      have hand_sup : ∀ᵐ e ∂(K z), (η e : EReal) ≤ etaOver ν η ζ K z := by
        rw [etaOver_of_ne_zero _ _ _ _ hz, jumpEssSup_def]
        exact ae_le_essSup (f := fun e ↦ (η e : EReal))
      have hand := hand_inf.and hand_sup
      rw [hK z hz hpos, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero] at hand
      have hae_z := (ae_restrict_iff' (hζ (measurableSet_singleton z))).mp
        (ae_iff.mpr (hand.resolve_left (measure_ne_top ν _)))
      filter_upwards [hae_z] with e he hζz
      obtain ⟨hl, hu⟩ := he hζz; rw [hζz]; exact hpoint z (η e) hl hu
    · push Not at hpos
      exact (ae_iff.mpr (by simpa using nonpos_iff_eq_zero.mp hpos)).mono fun e he hζz ↦
        absurd hζz he
  have h_fin_atoms :
      ∀ᵐ e ∂ν, ∀ z ∈ ((hfin.toFinset.erase 0 : Finset ℝ) : Set ℝ),
        ζ e = z → min a b ≤ 1 + φ (ζ e) * η e :=
    (ae_ball_iff (hfin.toFinset.erase 0).countable_toSet).mpr fun z hz ↦
      h_atom z (Finset.ne_of_mem_erase hz)
  filter_upwards [h0_all, h_fin_atoms] with e he0 hez
  by_cases hζ0 : ζ e = 0
  · exact he0 hζ0
  · exact hez (ζ e) (Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨hζ0, hfin.mem_toFinset.mpr ⟨e, rfl⟩⟩)) rfl

/-- **Uniform lower bound on jump returns (`Lemma 3.4`,
`main.tex` L802–813)**: there exists `c > 0`, independent of `φ_hat ∈ \bar{\mathcal{A}}`, such
that `c ≤ 1 + φ_hat ((s, (t, ω)), (τ t).ζ e) * (τ t).η e` almost everywhere under `𝕋.prod ν`. -/
theorem mf_jump_return_lower_bound {T Ω E : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {𝕋 : Measure T}
    [IsProbabilityMeasure 𝕋] {ν : Measure E} [IsFiniteMeasure ν]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (T_hor : ℝ≥0) (τ : T → InvestorType E)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    (hadm : IsAdmissibleMFTypeDist 𝕋 ν τ hη hζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ),
      IsAdmissibleMFStrategy ℱ T_hor (mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf) φ_hat →
      ∀ s ≤ T_hor, ∀ ω : Ω, ∀ᵐ q ∂(𝕋.prod ν),
        c ≤ 1 + φ_hat ((s, (q.1, ω)), (τ q.1).ζ q.2) * (τ q.1).η q.2 := by
  have hadm' := (isAdmissibleMFTypeDist_iff 𝕋 ν τ hη hζ).mp hadm
  have hmeas_slice (c : ℝ) (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ)
      (hφ : IsAdmissibleMFStrategy ℱ T_hor (mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf) φ_hat)
      (s : ℝ≥0) (ω : Ω) : MeasurableSet
        {q : T × E | c ≤ 1 + φ_hat ((s, (q.1, ω)), (τ q.1).ζ q.2) * (τ q.1).η q.2} := by
    have hφ_meas : Measurable φ_hat :=
      hφ.1.mono (MeasurableSpace.prod_mono (mfFullFiltration _ ℱ).predictable_le_prod le_rfl) le_rfl
    have hφ_slice : Measurable (fun q : T × ℝ ↦ φ_hat ((s, (q.1, ω)), q.2)) :=
      hφ_meas.comp ((measurable_const.prodMk (measurable_fst.prodMk measurable_const)).prodMk
        measurable_snd)
    exact measurableSet_le measurable_const
      (measurable_const.add ((hφ_slice.comp (measurable_fst.prodMk hζ)).mul hη))
  by_cases hfin : HasFiniteMeasureSupport 𝕋
  · obtain ⟨S, hS⟩ := hasFiniteMeasureSupport_iff.mp hfin
    have hS_ne : S.Nonempty := by rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hS
    let c : ℝ := S.inf' hS_ne (fun t ↦ min (aFin t) (bFin t))
    refine ⟨c, (Finset.lt_inf'_iff _).mpr fun t _ ↦ lt_min (haFin t).1 (hbFin t).1,
      fun φ_hat hφ s hs ω ↦ ?_⟩
    rw [Measure.ae_prod_iff_ae_ae (hmeas_slice c φ_hat hφ s ω)]
    filter_upwards [(ae_iff.mpr hS).and hadm'.2.2.1] with t ⟨htS, hfin_t⟩
    have h_nu := jump_return_lower_bound_of_mem_Icc (τ t).η_meas (τ t).ζ_meas hfin_t
      (fun z hz hpos ↦ mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz hpos)
      (haFin t).2 (hbFin t).2 (φ := fun z ↦ φ_hat ((s, (t, ω)), z))
      (fun z ↦ by
        have hz_mem := hφ.2.1 s hs (t, ω) z
        rwa [mfBarPhi_of_hasFiniteMeasureSupport hfin, mfBarPhiFinite_def,
          mfEtaOver_def, mfEtaUnder_def] at hz_mem)
    exact h_nu.mono fun e he ↦ (Finset.inf'_le _ htS).trans he
  · refine ⟨min aInf bInf, lt_min haInf.1 hbInf.1, fun φ_hat hφ s hs ω ↦ ?_⟩
    rw [Measure.ae_prod_iff_ae_ae (hmeas_slice (min aInf bInf) φ_hat hφ s ω)]
    filter_upwards [hadm'.2.2.1] with t hfin_t
    exact jump_return_lower_bound_of_mem_Icc (τ t).η_meas (τ t).ζ_meas hfin_t
      (fun z hz hpos ↦ mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz hpos)
      haInf.2 hbInf.2 (φ := fun z ↦ φ_hat ((s, (t, ω)), z))
      (fun z ↦ by
        have hz_mem := hφ.2.1 s hs (t, ω) z
        rwa [mfBarPhi_of_not_hasFiniteMeasureSupport hfin, mfBarPhiInfinite_def,
          mfEtaOver_def, mfEtaUnder_def] at hz_mem)

/-- Uniform absolute bound `|x| ≤ c₀⁻¹` for any admissible portfolio weight
`x ∈ mfBarPhi 𝕋 ν τ ... t₀ z` whenever `mfEtaUnder` and `mfEtaOver` are separated from `0` by `c₀`
(`Lemma 3.8`, part `(i)`, `main.tex` L906–907). -/
theorem abs_mem_mfBarPhi_le {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {𝕋 : Measure T} {ν : Measure E} [IsFiniteMeasure ν]
    {τ : T → InvestorType E} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {t₀ : T}
    (ht₀ : ∀ z : ℝ, (c₀ : EReal) ≤ mfEtaOver ν τ hη hζ t₀ z ∧
      mfEtaUnder ν τ hη hζ t₀ z ≤ ((-c₀ : ℝ) : EReal))
    {z x : ℝ} (hx : x ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t₀ z) :
    |x| ≤ c₀⁻¹ := by
  have h_bound (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
      (hmem : x ∈ Set.Icc (-(1 - a) * erealInvReal (mfEtaOver ν τ hη hζ t₀ z))
        (-(1 - b) * erealInvReal (mfEtaUnder ν τ hη hζ t₀ z))) : |x| ≤ c₀⁻¹ := by
    obtain ⟨hl_over, hu_under⟩ := ht₀ z
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have h_inv : 0 ≤ erealInvReal (mfEtaOver ν τ hη hζ t₀ z) ∧
          erealInvReal (mfEtaOver ν τ hη hζ t₀ z) ≤ c₀⁻¹ := by
        induction ho : mfEtaOver ν τ hη hζ t₀ z using EReal.rec with
        | bot => rw [ho] at hl_over; exact absurd hl_over (EReal.bot_lt_coe c₀).not_ge
        | top => simp [inv_nonneg.mpr hc₀.le]
        | coe u_r =>
          rw [ho, EReal.coe_le_coe_iff] at hl_over; simp only [erealInvReal_coe]
          exact ⟨inv_nonneg.mpr (hc₀.le.trans hl_over), inv_anti₀ hc₀ hl_over⟩
      nlinarith [hmem.1, sub_nonneg.mpr ha.2, ha.1, h_inv.1, h_inv.2]
    · have h_inv : 0 ≤ -(erealInvReal (mfEtaUnder ν τ hη hζ t₀ z)) ∧
          -(erealInvReal (mfEtaUnder ν τ hη hζ t₀ z)) ≤ c₀⁻¹ := by
        induction hu : mfEtaUnder ν τ hη hζ t₀ z using EReal.rec with
        | bot => simp [inv_nonneg.mpr hc₀.le]
        | top => rw [hu] at hu_under; exact absurd hu_under (EReal.coe_lt_top (-c₀)).not_ge
        | coe l_r =>
          rw [hu, EReal.coe_le_coe_iff] at hu_under; simp only [erealInvReal_coe]
          have : -(l_r⁻¹) = (-l_r)⁻¹ := by rw [inv_neg]
          rw [this]; exact ⟨inv_nonneg.mpr (by linarith), inv_anti₀ hc₀ (by linarith)⟩
      nlinarith [hmem.2, sub_nonneg.mpr hb.2, hb.1, h_inv.1, h_inv.2]
  by_cases hfin : HasFiniteMeasureSupport 𝕋
  · rw [mfBarPhi_of_hasFiniteMeasureSupport hfin, mfBarPhiFinite_def] at hx
    exact h_bound (aFin t₀) (bFin t₀) (haFin t₀) (hbFin t₀) hx
  · rw [mfBarPhi_of_not_hasFiniteMeasureSupport hfin, mfBarPhiInfinite_def] at hx
    exact h_bound aInf bInf haInf hbInf hx

/-! ### 4. Common-Noise Filtration, Mean-Wealth Components, and Mean-Field Equilibrium -/

/-- Marginal Poisson random measure `N(ds, de^{\mathtt{c}}, E^{\mathtt{i}})` on `ℝ≥0 × Ec`
(`main.tex` L595, L671–674). -/
def mfCommonPoisson {Ω Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (N : Ω → Measure (ℝ≥0 × (Ec × Ei))) (ω : Ω) : Measure (ℝ≥0 × Ec) :=
  (N ω).map (fun q ↦ (q.1, q.2.1))

theorem mfCommonPoisson_def {Ω Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (N : Ω → Measure (ℝ≥0 × (Ec × Ei))) (ω : Ω) :
    mfCommonPoisson N ω = (N ω).map (fun q ↦ (q.1, q.2.1)) := by rfl

@[simp]
theorem mfCommonPoisson_apply {Ω Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (N : Ω → Measure (ℝ≥0 × (Ec × Ei))) (ω : Ω) {B : Set (ℝ≥0 × Ec)} (hB : MeasurableSet B) :
    mfCommonPoisson N ω B = N ω ((fun q : ℝ≥0 × (Ec × Ei) ↦ (q.1, q.2.1)) ⁻¹' B) := by
  rw [mfCommonPoisson_def]
  exact Measure.map_apply (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hB

/-- Raw common-noise filtration `\sigma(W^0_s, N((0, s] \times A \times E^{\mathtt{i}}) : s \le t,
A \in \mathcal{E}^{\mathtt{c}})` (`main.tex` L671–674). -/
def mfCommonFiltrationRaw {Ω Ec Ei : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec]
    [MeasurableSpace Ei] (W0 : ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × (Ec × Ei)))
    {ℱ : Filtration ℝ≥0 mΩ} (hW0 : Adapted ℱ W0)
    (hN : ∀ s : ℝ≥0, ∀ A : Set Ec, MeasurableSet A →
      Measurable[ℱ s] (fun ω ↦ N ω (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ)))) :
    Filtration ℝ≥0 mΩ where
  seq t :=
    (⨆ s ∈ Set.Iic t, MeasurableSpace.comap (W0 s) inferInstance) ⊔
      (⨆ s ∈ Set.Iic t, ⨆ (A : Set Ec) (_ : MeasurableSet A),
        MeasurableSpace.comap (fun ω ↦ mfCommonPoisson N ω (Set.Ioc 0 s ×ˢ A)) inferInstance)
  mono' _ _ hst := sup_le_sup
    (iSup₂_le fun s hs ↦ le_iSup₂_of_le s (hs.trans hst) le_rfl)
    (iSup₂_le fun s hs ↦ iSup₂_le fun A hA ↦
      le_iSup₂_of_le s (hs.trans hst) (le_iSup₂_of_le A hA le_rfl))
  le' t := sup_le
    (iSup₂_le fun s hs ↦ ((hW0 s).mono (ℱ.mono hs) le_rfl).comap_le.trans (ℱ.le t))
    (iSup₂_le fun s hs ↦ iSup₂_le fun A hA ↦ by
      have heq : (fun ω ↦ mfCommonPoisson N ω (Set.Ioc 0 s ×ˢ A)) =
          fun ω ↦ N ω (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ)) := by
        ext ω; rw [mfCommonPoisson_apply N ω (measurableSet_Ioc.prod hA)]; congr 1; ext q; simp
      rw [heq]; exact ((hN s A hA).mono (ℱ.mono hs) le_rfl).comap_le.trans (ℱ.le t))

@[simp]
theorem mfCommonFiltrationRaw_apply {Ω Ec Ei : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec]
    [MeasurableSpace Ei] (W0 : ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × (Ec × Ei)))
    {ℱ : Filtration ℝ≥0 mΩ} (hW0 : Adapted ℱ W0)
    (hN : ∀ s : ℝ≥0, ∀ A : Set Ec, MeasurableSet A →
      Measurable[ℱ s] (fun ω ↦ N ω (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ)))) (t : ℝ≥0) :
    mfCommonFiltrationRaw W0 N hW0 hN t =
      (⨆ s ∈ Set.Iic t, MeasurableSpace.comap (W0 s) inferInstance) ⊔
        (⨆ s ∈ Set.Iic t, ⨆ (A : Set Ec) (_ : MeasurableSet A),
          MeasurableSpace.comap (fun ω ↦ mfCommonPoisson N ω (Set.Ioc 0 s ×ˢ A))
            inferInstance) := by
  rfl

/-- Null-augmented common-noise filtration `\mathcal{F}^0_t` (`main.tex` L671–674). -/
def mfCommonFiltration {Ω Ec Ei : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec]
    [MeasurableSpace Ei] (P : Measure Ω) (W0 : ℝ≥0 → Ω → ℝ)
    (N : Ω → Measure (ℝ≥0 × (Ec × Ei))) {ℱ : Filtration ℝ≥0 mΩ} (hW0 : Adapted ℱ W0)
    (hN : ∀ s : ℝ≥0, ∀ A : Set Ec, MeasurableSet A →
      Measurable[ℱ s] (fun ω ↦ N ω (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ)))) :
    Filtration ℝ≥0 mΩ :=
  (mfCommonFiltrationRaw W0 N hW0 hN).ambientNullAugmentation P

theorem mfCommonFiltration_def {Ω Ec Ei : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ec]
    [MeasurableSpace Ei] (P : Measure Ω) (W0 : ℝ≥0 → Ω → ℝ)
    (N : Ω → Measure (ℝ≥0 × (Ec × Ei))) {ℱ : Filtration ℝ≥0 mΩ} (hW0 : Adapted ℱ W0)
    (hN : ∀ s : ℝ≥0, ∀ A : Set Ec, MeasurableSet A →
      Measurable[ℱ s] (fun ω ↦ N ω (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ)))) :
    mfCommonFiltration P W0 N hW0 hN =
      (mfCommonFiltrationRaw W0 N hW0 hN).ambientNullAugmentation P := by
  rfl

/-- Geometric mean initial wealth `\bar{x}_0 = \exp \int_{\mathtt{T}} \log x_0^{\mathtt{t}} \,
\mathbb{T}(d\mathtt{t})` (`\eqref{eq:mean_components}`, `main.tex` L598–608). -/
def mfMeanX0 {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] (𝕋 : Measure T)
    (τ : T → InvestorType E) : ℝ :=
  Real.exp (∫ t, Real.log (τ t).x₀ ∂𝕋)

theorem mfMeanX0_def {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] (𝕋 : Measure T)
    (τ : T → InvestorType E) : mfMeanX0 𝕋 τ = Real.exp (∫ t, Real.log (τ t).x₀ ∂𝕋) := by rfl

/-- Mean drift coefficient `\overline{\tau\pi}` (`\eqref{eq:mean_components}`,
`main.tex` L598–608). -/
def mfMeanDrift {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] (𝕋 : Measure T)
    (τ : T → InvestorType E) (π : T → ℝ → ℝ) : ℝ :=
  ∫ t, ((τ t).r + π t 0 * ((τ t).κ - (τ t).r) -
    (1 / 2 : ℝ) * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * (π t 0) ^ 2) ∂𝕋

theorem mfMeanDrift_def {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] (𝕋 : Measure T)
    (τ : T → InvestorType E) (π : T → ℝ → ℝ) :
    mfMeanDrift 𝕋 τ π = ∫ t, ((τ t).r + π t 0 * ((τ t).κ - (τ t).r) -
      (1 / 2 : ℝ) * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * (π t 0) ^ 2) ∂𝕋 := by rfl

/-- Mean common-Brownian volatility `\overline{\sigma^0 \pi}` (`\eqref{eq:mean_components}`,
`main.tex` L598–608). -/
def mfMeanCommonVol {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] (𝕋 : Measure T)
    (τ : T → InvestorType E) (π : T → ℝ → ℝ) : ℝ :=
  ∫ t, (τ t).σ₀ * π t 0 ∂𝕋

theorem mfMeanCommonVol_def {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] (𝕋 : Measure T)
    (τ : T → InvestorType E) (π : T → ℝ → ℝ) :
    mfMeanCommonVol 𝕋 τ π = ∫ t, (τ t).σ₀ * π t 0 ∂𝕋 := by rfl

/-- Mean jump multiplier `\overline{1 + (\pi \circ \zeta)\eta}(e^{\mathtt{c}})`
(`\eqref{eq:mean_jumps}`, `main.tex` L598–608). -/
def mfMeanJump {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec] [MeasurableSpace Ei]
    (𝕋 : Measure T) (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (π : T → ℝ → ℝ) (ec : Ec) : ℝ :=
  Real.exp (∫ q : T × Ei,
    Real.log (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2)) ∂(𝕋.prod νi))

theorem mfMeanJump_def {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (𝕋 : Measure T) (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (π : T → ℝ → ℝ) (ec : Ec) :
    mfMeanJump 𝕋 νi τ π ec = Real.exp (∫ q : T × Ei,
      Real.log (1 + π q.1 ((τ q.1).ζ (ec, q.2)) * (τ q.1).η (ec, q.2)) ∂(𝕋.prod νi)) := by rfl

/-- Closed-form geometric mean wealth process `\bar{X}^\pi_t(\omega)` of `\eqref{eq:closed_from_y}`
(`main.tex` L834). -/
def mfGeometricMeanWealth {T Ω Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (𝕋 : Measure T) (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (W0 : ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × (Ec × Ei))) (π : T → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  mfMeanX0 𝕋 τ *
    Real.exp (mfMeanDrift 𝕋 τ π * (t : ℝ) + mfMeanCommonVol 𝕋 τ π * W0 t ω +
      ∫ r in Set.Ioc 0 t ×ˢ Set.univ, Real.log (mfMeanJump 𝕋 νi τ π r.2) ∂(mfCommonPoisson N ω))

theorem mfGeometricMeanWealth_def {T Ω Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (𝕋 : Measure T) (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (W0 : ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × (Ec × Ei))) (π : T → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    mfGeometricMeanWealth 𝕋 νi τ W0 N π t ω =
      mfMeanX0 𝕋 τ *
        Real.exp (mfMeanDrift 𝕋 τ π * (t : ℝ) + mfMeanCommonVol 𝕋 τ π * W0 t ω +
          ∫ r in Set.Ioc 0 t ×ˢ Set.univ,
            Real.log (mfMeanJump 𝕋 νi τ π r.2) ∂(mfCommonPoisson N ω)) := by
  rfl

theorem mfGeometricMeanWealth_pos {T Ω Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (𝕋 : Measure T) (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (W0 : ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × (Ec × Ei))) (π : T → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 < mfGeometricMeanWealth 𝕋 νi τ W0 N π t ω := by
  rw [mfGeometricMeanWealth_def]
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Conditional geometric mean wealth `\bar{X}^{\hat{\phi}}_t = \exp \bar{\mathbb{E}}[\log
X^{\hat{\phi}}_t \mid \mathcal{F}^0_T]` (`main.tex` L827, L884). -/
def mfCondGeomMeanWealth {T Ω E : Type*} [mT : MeasurableSpace T] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] (P : Measure Ω)
    (mF0 : MeasurableSpace (T × Ω)) {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (τ : T → InvestorType E)
    (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) (t : ℝ≥0) (p : T × Ω) : ℝ :=
  Real.exp ((𝕋.prod P)[fun q ↦ Real.log (mfWealth 𝕋 hW hW0 N τ φ_hat t q) | mF0] p)

theorem mfCondGeomMeanWealth_def {T Ω E : Type*} [mT : MeasurableSpace T] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] (P : Measure Ω)
    (mF0 : MeasurableSpace (T × Ω)) {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (τ : T → InvestorType E)
    (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) (t : ℝ≥0) (p : T × Ω) :
    mfCondGeomMeanWealth 𝕋 P mF0 hW hW0 N τ φ_hat t p =
      Real.exp ((𝕋.prod P)[fun q ↦ Real.log (mfWealth 𝕋 hW hW0 N τ φ_hat t q) | mF0] p) := by
  rfl

/-- Representative investor's objective functional `\bar{\mathbb{E}}[u(X^{\hat{\phi}}_T,
\bar{X}^{\hat{\pi}^\star}_T)]` (`main.tex` L874, L888–894). -/
def mfObjective {T Ω E : Type*} [mT : MeasurableSpace T] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] (P : Measure Ω)
    (mF0 : MeasurableSpace (T × Ω)) {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (τ : T → InvestorType E) (T_hor : ℝ≥0)
    (φ_hat pi_star : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) : ℝ :=
  ∫ p, relUtilityReal (τ p.1).α (τ p.1).θ
    (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
    (mfCondGeomMeanWealth 𝕋 P mF0 hW hW0 N τ pi_star T_hor p) ∂(𝕋.prod P)

theorem mfObjective_def {T Ω E : Type*} [mT : MeasurableSpace T] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] (P : Measure Ω)
    (mF0 : MeasurableSpace (T × Ω)) {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (τ : T → InvestorType E) (T_hor : ℝ≥0)
    (φ_hat pi_star : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) :
    mfObjective 𝕋 P mF0 hW hW0 N τ T_hor φ_hat pi_star =
      ∫ p, relUtilityReal (τ p.1).α (τ p.1).θ
        (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
        (mfCondGeomMeanWealth 𝕋 P mF0 hW hW0 N τ pi_star T_hor p) ∂(𝕋.prod P) := by
  rfl

/-- Mean-field equilibrium (`Definition 3.7`,
`main.tex` L888–894). -/
def IsMFEquilibrium {T Ω E : Type*} [mT : MeasurableSpace T] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] (P : Measure Ω)
    (mF0 : MeasurableSpace (T × Ω)) {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (τ : T → InvestorType E) (T_hor : ℝ≥0)
    (barPhi : T → ℝ → Set ℝ) (pi_star : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) : Prop :=
  IsAdmissibleMFStrategy ℱ T_hor barPhi pi_star ∧
  ∀ φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ, IsAdmissibleMFStrategy ℱ T_hor barPhi φ_hat →
    mfObjective 𝕋 P mF0 hW hW0 N τ T_hor φ_hat pi_star ≤
      mfObjective 𝕋 P mF0 hW hW0 N τ T_hor pi_star pi_star

theorem isMFEquilibrium_iff {T Ω E : Type*} [mT : MeasurableSpace T] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] (P : Measure Ω)
    (mF0 : MeasurableSpace (T × Ω)) {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (τ : T → InvestorType E) (T_hor : ℝ≥0)
    (barPhi : T → ℝ → Set ℝ) (pi_star : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) :
    IsMFEquilibrium 𝕋 P mF0 hW hW0 N τ T_hor barPhi pi_star ↔
      IsAdmissibleMFStrategy ℱ T_hor barPhi pi_star ∧
      ∀ φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ, IsAdmissibleMFStrategy ℱ T_hor barPhi φ_hat →
        mfObjective 𝕋 P mF0 hW hW0 N τ T_hor φ_hat pi_star ≤
          mfObjective 𝕋 P mF0 hW hW0 N τ T_hor pi_star pi_star := Iff.rfl

/-- Signal-driven mean-field equilibrium (`Definition 3.7`,
`main.tex` L888–894). -/
def IsSignalDrivenMFEquilibrium {T Ω E : Type*} [mT : MeasurableSpace T] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋] (P : Measure Ω)
    (mF0 : MeasurableSpace (T × Ω)) {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (τ : T → InvestorType E) (T_hor : ℝ≥0)
    (barPhi : T → ℝ → Set ℝ) (π_star : T → ℝ → ℝ) : Prop :=
  IsSignalDrivenMFStrategy barPhi π_star ∧
  IsMFEquilibrium 𝕋 P mF0 hW hW0 N τ T_hor barPhi (mfSignalDrivenLift T Ω π_star)

theorem isSignalDrivenMFEquilibrium_iff {T Ω E : Type*} [mT : MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] (𝕋 : Measure T) [IsProbabilityMeasure 𝕋]
    (P : Measure Ω) (mF0 : MeasurableSpace (T × Ω)) {ℱ : Filtration ℝ≥0 mΩ}
    {W W0 : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW0 : IsFilteredPreBrownianReal ℱ W0 P) (N : Ω → Measure (ℝ≥0 × E))
    (τ : T → InvestorType E) (T_hor : ℝ≥0) (barPhi : T → ℝ → Set ℝ) (π_star : T → ℝ → ℝ) :
    IsSignalDrivenMFEquilibrium 𝕋 P mF0 hW hW0 N τ T_hor barPhi π_star ↔
      IsSignalDrivenMFStrategy barPhi π_star ∧
      IsMFEquilibrium 𝕋 P mF0 hW hW0 N τ T_hor barPhi (mfSignalDrivenLift T Ω π_star) :=
  Iff.rfl

end Papers.arxiv_2503_16039

end
