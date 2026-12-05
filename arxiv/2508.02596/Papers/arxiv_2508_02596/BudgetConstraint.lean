module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.Model

import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# True Martingale Deflator and Admissible Budget Constraint (`arXiv:2508.02596`, Section 3.1)

Formalizes the Black–Scholes local martingale deflator
$$Y_t = \exp\!\left(-r t - \lambda W_t - \frac{1}{2}\lambda^2 t\right),$$
verifies that $Y_t S^0_t$ and $Y_t S_t$ are true $(\mathbb{F}, \mathbb{P})$-martingales, proves
that $M_t := Y_t X_t + \int_0^t Y_s c_s \, ds$ is a nonnegative local martingale starting at $x$,
and establishes the intertemporal budget constraint for arbitrary (possibly unbounded) stopping
times $\tau$ (Lemma 3.1, `\label{lem:budget-Y}`).

## Main declarations

* `Papers.«arxiv-2508.02596».martingaleDeflator`,
  `Papers.«arxiv-2508.02596».martingaleDeflator_pos`,
  `Papers.«arxiv-2508.02596».martingaleDeflator_mul_moneyMarketAccount`,
  `Papers.«arxiv-2508.02596».martingaleDeflator_mul_riskyAsset`
* `Papers.«arxiv-2508.02596».stoppingHorizonSet`
* `Papers.«arxiv-2508.02596».deflatedWealthPlusConsumption_eq_indist`
* `Papers.«arxiv-2508.02596».budget_constraint_stoppingTime`
* `Papers.«arxiv-2508.02596».budget_constraint_real`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Subsection 3.1):
  * Martingale deflator $Y_t$: `martingaleDeflator`,
    `martingaleDeflator_mul_moneyMarketAccount`, `martingaleDeflator_mul_riskyAsset`.
  * Local martingale $M_t = Y_t X_t + \int_0^t Y_s c_s \, ds$:
    `deflatedWealthPlusConsumption_eq_indist`.
  * Lemma 3.1 (`\label{lem:budget-Y}`, `\eqref{eq:budget-Y}`):
    `budget_constraint_stoppingTime`, `budget_constraint_real`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

/-! ### True martingale deflator -/

section Deflator

variable {Ω : Type*}

/-- Black–Scholes martingale deflator
`Y_t = exp (-r t - λ W_t - (1 / 2) λ^2 t) = e^{-r t} exponentialMartingale (-λ) W t`
(Subsection 3.1). -/
def martingaleDeflator (r lam : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-r * (t : ℝ)) * TauCeti.Probability.exponentialMartingale (-lam) W t ω

/-- Definitional unfolding of `martingaleDeflator`. -/
theorem martingaleDeflator_def (r lam : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    martingaleDeflator r lam W t ω =
      Real.exp (-r * (t : ℝ)) * TauCeti.Probability.exponentialMartingale (-lam) W t ω := rfl

/-- Explicit exponential form `Y_t = exp (-r t - λ W_t - (1 / 2) λ^2 t)`. -/
theorem martingaleDeflator_eq_exp (r lam : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    martingaleDeflator r lam W t ω =
      Real.exp (-r * (t : ℝ) - lam * W t ω - (1 / 2) * lam ^ 2 * (t : ℝ)) := by
  rw [martingaleDeflator_def, exponentialMartingale_def, ← Real.exp_add]
  congr 1; ring

/-- The martingale deflator is strictly positive everywhere. -/
theorem martingaleDeflator_pos (r lam : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < martingaleDeflator r lam W t ω :=
  mul_pos (Real.exp_pos _) (exponentialMartingale_pos (-lam) W t ω)

/-- `Y_t S^0_t = exponentialMartingale (-λ) W t` is a true `(ℱ, P)`-martingale. -/
theorem martingaleDeflator_mul_moneyMarketAccount {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (r lam : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ martingaleDeflator r lam W t ω * moneyMarketAccount r t) ℱ P := by
  have heq : (fun (t : ℝ≥0) ω ↦ martingaleDeflator r lam W t ω * moneyMarketAccount r t) =
      exponentialMartingale (-lam) W := by
    ext t ω
    rw [martingaleDeflator_def, moneyMarketAccount_apply, mul_comm (Real.exp (-r * (t : ℝ))),
      mul_assoc, ← Real.exp_add]
    simp
  rw [heq]
  exact hW.martingale_exponentialMartingale (-lam)

/-- `Y_t S_t = s₀ exponentialMartingale (σ - λ) W t` is a true `(ℱ, P)`-martingale. -/
theorem martingaleDeflator_mul_riskyAsset {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (s₀ r σ lam : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ martingaleDeflator r lam W t ω * riskyAsset s₀ r σ lam W t ω)
      ℱ P := by
  have heq : (fun (t : ℝ≥0) ω ↦ martingaleDeflator r lam W t ω * riskyAsset s₀ r σ lam W t ω) =
      s₀ • exponentialMartingale (σ - lam) W := by
    ext t ω
    rw [martingaleDeflator_eq_exp, riskyAsset_def, geometricBrownianMotion_def]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [exponentialMartingale_def, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [heq]
  exact (hW.martingale_exponentialMartingale (σ - lam)).smul s₀

end Deflator

/-! ### Stopping-horizon set and local martingale representation -/

section BudgetProof

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Time interval `(0, τ]` in `ℝ≥0` associated with a stopping time value `τ : WithTop ℝ≥0`:
equals `Set.Ioc 0 u` when `τ = u` and `Set.Ioi 0` when `τ = ⊤`. -/
def stoppingHorizonSet (τ : WithTop ℝ≥0) : Set ℝ≥0 :=
  {s : ℝ≥0 | (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ}

/-- Definitional unfolding of `stoppingHorizonSet`. -/
theorem stoppingHorizonSet_def (τ : WithTop ℝ≥0) :
    stoppingHorizonSet τ =
      {s : ℝ≥0 | (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ} :=
  rfl

/-- At a finite time `u : ℝ≥0`, `stoppingHorizonSet u = Set.Ioc 0 u`. -/
theorem stoppingHorizonSet_coe (u : ℝ≥0) :
    stoppingHorizonSet (u : WithTop ℝ≥0) = Set.Ioc 0 u := by
  ext s
  simp only [stoppingHorizonSet, Set.mem_ofPred_eq, Set.mem_Ioc, WithTop.coe_pos,
    WithTop.coe_le_coe]

/-- At `⊤`, `stoppingHorizonSet ⊤ = Set.Ioi 0`. -/
@[simp]
theorem stoppingHorizonSet_top :
    stoppingHorizonSet (⊤ : WithTop ℝ≥0) = Set.Ioi 0 := by
  ext s
  simp only [stoppingHorizonSet, Set.mem_ofPred_eq, Set.mem_Ioi, WithTop.coe_pos, le_top,
    and_true]

/-- Measurability of `stoppingHorizonSet τ`. -/
theorem measurableSet_stoppingHorizonSet (τ : WithTop ℝ≥0) :
    MeasurableSet (stoppingHorizonSet τ) :=
  (measurableSet_Ioi (a := (0 : WithTop ℝ≥0))).inter measurableSet_Iic
    |>.preimage WithTop.measurable_coe

/-- Monotonicity of `stoppingHorizonSet`. -/
theorem stoppingHorizonSet_mono {τ₁ τ₂ : WithTop ℝ≥0} (h : τ₁ ≤ τ₂) :
    stoppingHorizonSet τ₁ ⊆ stoppingHorizonSet τ₂ :=
  fun _ hs ↦ ⟨hs.1, hs.2.trans h⟩

/-- Increasing union of truncated stopping-horizon sets `stoppingHorizonSet (min m τ)`
recovers `stoppingHorizonSet τ` for every `τ : WithTop ℝ≥0` (finite or `⊤`). -/
theorem iUnion_stoppingHorizonSet_min_nat (τ : WithTop ℝ≥0) :
    (⋃ m : ℕ, stoppingHorizonSet (min (m : WithTop ℝ≥0) τ)) = stoppingHorizonSet τ := by
  ext s
  simp only [mem_iUnion, stoppingHorizonSet, Set.mem_ofPred_eq, le_min_iff]
  refine ⟨fun ⟨m, hs0, _, hsτ⟩ ↦ ⟨hs0, hsτ⟩, fun ⟨hs0, hsτ⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (s : ℝ)
  refine ⟨m, hs0, ?_, hsτ⟩
  exact WithTop.coe_le_coe.mpr (by exact_mod_cast hm)

private lemma ae_integrableOn_mul_of_continuous {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Y c : ℝ≥0 → Ω → ℝ} (hY_pred : IsStronglyPredictable ℱ Y)
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hc_pred : IsStronglyPredictable ℱ c)
    (hc_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ c s ω) (Ioc 0 T) nnvolume) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ Y s ω * c s ω) (Ioc 0 T) nnvolume := by
  filter_upwards [hY_cont, hc_int] with ω hcY hci T
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (continuous_abs.comp hcY).continuousOn
  refine ((hci T).norm.const_mul (max C 0)).mono'
    ((((hY_pred.mul hc_pred).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hCs : |Y s ω| ≤ C := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using hC s ⟨zero_le, hs.2⟩
      exact mul_le_mul_of_nonneg_right (hCs.trans (le_max_left _ _)) (abs_nonneg _))

private lemma ae_integrableOn_of_locL1 {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {c : ℝ≥0 → Ω → ℝ} (hc : IsLocL1Control ℱ P c) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ c s ω) (Ioc 0 T) nnvolume := by
  have hnat : ∀ᵐ ω ∂P, ∀ n : ℕ, IntegrableOn (fun s ↦ c s ω) (Ioc 0 (n : ℝ≥0)) nnvolume := by
    rw [ae_all_iff]
    intro n
    have hprod : Integrable (Function.uncurry c)
        ((nnvolume.restrict (Ioc 0 (n : ℝ≥0))).prod P) := by
      simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_def] using hc.2.2 (n : ℝ≥0)
    exact hprod.prod_left_ae
  refine hnat.mono fun ω hn T ↦ ?_
  obtain ⟨n, hTn⟩ := exists_nat_ge (T : ℝ)
  have hsub : Ioc (0 : ℝ≥0) T ⊆ Ioc (0 : ℝ≥0) (n : ℝ≥0) :=
    Ioc_subset_Ioc_right (by exact_mod_cast hTn)
  exact (hn n).mono_set hsub

/-- **Deflated wealth plus cumulative deflated consumption is a local Itô integral**:
for any admissible wealth process `X` starting at `x`, there exists a locally Brownian-integrable
process `H` such that
`Y_t X_t + ∫_0^t Y_s c_s ds = x + hW.localItoIntegral H t` up to `P`-indistinguishability. -/
theorem deflatedWealthPlusConsumption_eq_indist {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {r σ lam x : ℝ} {c π X : ℝ≥0 → Ω → ℝ}
    (hc : IsLocL1Control ℱ P c) (hX : IsWealthProcess ℱ W P r σ lam x c π X) :
    ∃ H : ℝ≥0 → Ω → ℝ, LocallyBrownianIntegrable ℱ P H ∧
      (fun (t : ℝ≥0) ω ↦ martingaleDeflator r lam W t ω * X t ω +
        ∫ s in Ioc 0 t, martingaleDeflator r lam W s ω * c s ω ∂nnvolume) ≡ᵐ[P]
      fun (t : ℝ≥0) ω ↦ x + hX.2.isFilteredPreBrownian.localItoIntegral H t ω := by
  have hW := hX.2.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hcW := hX.2.ae_continuous_W
  let Z : ℝ≥0 → Ω → ℝ := hW.stochasticExp (fun _ _ ↦ -lam)
  have hZ := itoProcess_stochasticExp_const hW hcW (-lam)
  have hYtilde := itoProcess_exp_mul hZ (-r)
  have hprod := itoProcess_mul hYtilde hX.2
  have hindZ := hW.stochasticExp_const_indist hcW (-lam)
  have hindY : (fun (t : ℝ≥0) ω ↦ Real.exp (-r * (t : ℝ)) * Z t ω) ≡ᵐ[P]
      martingaleDeflator r lam W :=
    hindZ.mono fun ω hω t ↦ by
      dsimp only [Z, martingaleDeflator]
      rw [hω t]
  have hYc_int := ae_integrableOn_mul_of_continuous hYtilde.isStronglyPredictable_X
    hYtilde.ae_continuous_X hc.1 (ae_integrableOn_of_locL1 hc)
  refine ⟨_, hprod.locallyBrownianIntegrable_diff, ?_⟩
  filter_upwards [hprod.eq_indist, hindY, hX.1, hYc_int,
    hW.stochasticExp_zero_time_ae_eq hcW
      ((locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const)]
    with ω hprodω hYω hX0 hYcω hZ0 t
  have hprod_t := hprodω t
  have hInt_drift : (∫ s in Ioc 0 t,
        ((Real.exp (-r * (s : ℝ)) * Z s ω) * (r * X s ω + σ * lam * π s ω - c s ω) +
          X s ω * (Real.exp (-r * (s : ℝ)) * (-r * Z s ω + (0 : ℝ≥0 → Ω → ℝ) s ω)) +
          (Real.exp (-r * (s : ℝ)) * (-lam * Z s ω)) * (σ * π s ω)) ∂nnvolume) =
      -(∫ s in Ioc 0 t, martingaleDeflator r lam W s ω * c s ω ∂nnvolume) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hYs := hYω s
    rw [← hYs]; dsimp only [Pi.zero_apply]; ring
  have hZ0' : hW.stochasticExp (fun _ _ ↦ -lam) 0 ω = 1 := hZ0
  have hYt : Real.exp (-r * (t : ℝ)) * hW.stochasticExp (fun _ _ ↦ -lam) t ω =
      martingaleDeflator r lam W t ω := hYω t
  rw [← hYt, hprod_t, hZ0', hX0, hInt_drift]
  simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one]
  ring

private lemma lintegral_stoppedValue_nonneg_localItoIntegral_le {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) {x : ℝ} (hx : 0 ≤ x)
    (hnonneg : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ x + hW.localItoIntegral H t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal
      (stoppedValue (fun t ω ↦ x + hW.localItoIntegral H t ω)
        (fun ω ↦ min (T : WithTop ℝ≥0) (τ ω)) ω) ∂P ≤ ENNReal.ofReal x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ x + hW.localItoIntegral H t ω
  have hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω) :=
    (hW.ae_continuous_localItoIntegral hcW hH).mono fun _ hc ↦ continuous_const.add hc
  have hloc := hW.locally_martingale_localItoIntegral hcW hH
  have hM_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P :=
    ⟨hloc.localSeq, hloc.isLocalizingSequence_localSeq, fun n ↦ by
      have hm := hloc.stoppedProcess_localSeq n
      have hconst : Martingale
          (stoppedProcess (fun _ ↦ {ω | ⊥ < hloc.localSeq n ω}.indicator (fun _ ↦ x))
            (hloc.localSeq n)) ℱ P := by
        have heq : stoppedProcess
            (fun _ ↦ {ω | ⊥ < hloc.localSeq n ω}.indicator (fun _ ↦ x))
            (hloc.localSeq n) =
            fun _ ω ↦ {ω | ⊥ < hloc.localSeq n ω}.indicator (fun _ ↦ x) ω := by
          ext t ω
          by_cases hle : (t : WithTop ℝ≥0) ≤ hloc.localSeq n ω
          · rw [stoppedProcess_eq_of_le hle]
          · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
        rw [heq]
        have hm0 : MeasurableSet[ℱ 0] {ω | (⊥ : WithTop ℝ≥0) < hloc.localSeq n ω} := by
          have hc : MeasurableSet[ℱ 0] {ω | hloc.localSeq n ω ≤ (⊥ : WithTop ℝ≥0)}ᶜ :=
            (hloc.isLocalizingSequence_localSeq.isStoppingTime n 0).compl
          have hset : {ω | (⊥ : WithTop ℝ≥0) < hloc.localSeq n ω} =
              {ω | hloc.localSeq n ω ≤ (⊥ : WithTop ℝ≥0)}ᶜ := by
            ext ω; simp [pos_iff_ne_zero]
          rwa [hset]
        exact martingale_const_fun ℱ P
          ((stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ x)).indicator hm0)
          ((integrable_const x).indicator (ℱ.le 0 _ hm0))
      have hsum := hconst.add hm
      have had (t : ℝ≥0) : StronglyMeasurable[ℱ t]
          (stoppedProcess (fun u ↦ {ω | ⊥ < hloc.localSeq n ω}.indicator (M u))
            (hloc.localSeq n) t) := by
        have hadd : StronglyMeasurable[ℱ t]
            (stoppedProcess (fun _ ↦ {ω | ⊥ < hloc.localSeq n ω}.indicator (fun _ ↦ x))
                (hloc.localSeq n) t +
              stoppedProcess (fun u ↦ {ω | ⊥ < hloc.localSeq n ω}.indicator
                (hW.localItoIntegral H u)) (hloc.localSeq n) t) :=
          (hconst.stronglyAdapted t).add (hm.stronglyAdapted t)
        have hfeq :
            (stoppedProcess (fun _ ↦ {ω | ⊥ < hloc.localSeq n ω}.indicator (fun _ ↦ x))
                (hloc.localSeq n) t +
              stoppedProcess (fun u ↦ {ω | ⊥ < hloc.localSeq n ω}.indicator
                (hW.localItoIntegral H u)) (hloc.localSeq n) t) =
            stoppedProcess (fun u ↦ {ω | ⊥ < hloc.localSeq n ω}.indicator (M u))
              (hloc.localSeq n) t :=
          funext fun ω ↦ by
            simp only [M, stoppedProcess, Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq]
            split_ifs <;> ring
        exact hfeq ▸ hadd
      refine hsum.congr had (fun t ↦ .of_forall fun ω ↦ ?_)
      simp only [M, stoppedProcess, Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> ring⟩
  let Y (k : ℕ) : ℝ≥0 → Ω → ℝ := stoppedProcess
    (fun u ↦ {ω | ⊥ < hM_loc.localSeq k ω}.indicator (M u)) (hM_loc.localSeq k)
  have hY_mart (k : ℕ) : Martingale (Y k) ℱ P := hM_loc.stoppedProcess_localSeq k
  have hY_nn (k : ℕ) (t : ℝ≥0) : 0 ≤ᵐ[P] Y k t := by
    filter_upwards [hnonneg] with ω hω
    dsimp only [Y, stoppedProcess]
    by_cases hmem : ⊥ < hM_loc.localSeq k ω
    · rw [Set.indicator_of_mem hmem]; exact hω _
    · rw [Set.indicator_of_notMem hmem]; rfl
  let σ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
    min (T : WithTop ℝ≥0) (TauCeti.dyadicCeilTime n (τ ω))
  have hσ_st (n : ℕ) : IsStoppingTime ℱ (σ n) :=
    (isStoppingTime_const ℱ T).min (hτ.dyadicCeilTime n)
  have hσ_cnt (n : ℕ) : (range (σ n)).Countable :=
    ((countable_singleton (T : WithTop ℝ≥0)).mono range_const_subset).range_min
      (TauCeti.countable_range_dyadicCeilTime τ n)
  have hσ_bdd (n : ℕ) (ω : Ω) : σ n ω ≤ (T : WithTop ℝ≥0) := min_le_left _ _
  have hY_step (k n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (stoppedValue (Y k) (σ n) ω) ∂P ≤ ENNReal.ofReal x := by
    have hint := (hY_mart k).integrable_stoppedValue_of_countable_range
      (hσ_st n) (hσ_cnt n) (hσ_bdd n)
    have hcond := (hY_mart k).stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hσ_st n) (hσ_bdd n) (hσ_cnt n)
    have hnn_sv : 0 ≤ᵐ[P] stoppedValue (Y k) (σ n) := by
      have hae_all : ∀ᵐ ω ∂P, ∀ r ∈ range (σ n), 0 ≤ Y k r.untopA ω := by
        rw [ae_ball_iff (hσ_cnt n)]
        rintro r -
        exact hY_nn k r.untopA
      exact hae_all.mono fun ω hω ↦ hω (σ n ω) ⟨ω, rfl⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn_sv]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq1 : ∫ ω, stoppedValue (Y k) (σ n) ω ∂P = ∫ ω, Y k T ω ∂P := by
      rw [integral_congr_ae hcond, integral_condExp ((hσ_st n).measurableSpace_le)]
    have heq2 : ∫ ω, Y k T ω ∂P = ∫ ω, Y k 0 ω ∂P := by
      rw [← integral_condExp (ℱ.le 0)]
      exact integral_congr_ae ((hY_mart k).condExp_ae_eq zero_le)
    rw [heq1, heq2]
    calc ∫ ω, Y k 0 ω ∂P
        ≤ ∫ _ : Ω, x ∂P := by
          refine integral_mono_ae ((hY_mart k).integrable 0) (integrable_const x) ?_
          filter_upwards [hnonneg, hW.localItoIntegral_zero_time_ae_eq hcW hH] with ω _ h0_int
          have hbot : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ hM_loc.localSeq k ω := bot_le
          dsimp only [Y]
          rw [stoppedProcess_eq_of_le hbot]
          by_cases hmem : ⊥ < hM_loc.localSeq k ω
          · rw [Set.indicator_of_mem hmem]
            have h0 : M 0 ω = x := by simp [M, h0_int]
            exact h0.le
          · rw [Set.indicator_of_notMem hmem]; exact hx
      _ = x := by simp
  let τT : Ω → WithTop ℝ≥0 := fun ω ↦ min (T : WithTop ℝ≥0) (τ ω)
  have hmeas_step (k n : ℕ) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (stoppedValue (Y k) (σ n) ω)) P :=
    ((hY_mart k).integrable_stoppedValue_of_countable_range
      (hσ_st n) (hσ_cnt n) (hσ_bdd n)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hae_lim_step (k : ℕ) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ENNReal.ofReal (stoppedValue (Y k) (σ n) ω)) atTop
        (𝓝 (ENNReal.ofReal (stoppedValue (Y k) τT ω))) := by
    filter_upwards [hM_cont] with ω hcM
    have hYc : Continuous (fun t ↦ Y k t ω) := by
      by_cases hmem : ⊥ < hM_loc.localSeq k ω
      · have hmin_cont : Continuous (fun t : ℝ≥0 ↦
            (min (t : WithTop ℝ≥0) (hM_loc.localSeq k ω)).untopA) := by
          cases hseq : hM_loc.localSeq k ω with
          | top =>
            have heq : (fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) ⊤).untopA) = id := by
              ext t
              rw [min_top_right, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
              rfl
            rw [heq]; exact continuous_id
          | coe u =>
            have heq : (fun t : ℝ≥0 ↦
                (min (t : WithTop ℝ≥0) (u : WithTop ℝ≥0)).untopA) = fun t ↦ min t u := by
              ext t
              rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
                WithTop.untop_coe]
            rw [heq]; exact continuous_id.min continuous_const
        have heq : (fun t : ℝ≥0 ↦ Y k t ω) = fun t : ℝ≥0 ↦
            M (min (t : WithTop ℝ≥0) (hM_loc.localSeq k ω)).untopA ω := by
          ext t
          dsimp only [Y, stoppedProcess]
          exact Set.indicator_of_mem hmem _
        rw [heq]
        exact hcM.comp hmin_cont
      · have heq : (fun t : ℝ≥0 ↦ Y k t ω) = 0 := by
          ext t
          dsimp only [Y, stoppedProcess]
          exact Set.indicator_of_notMem hmem _
        rw [heq]; exact continuous_const
    have hconv := TauCeti.tendsto_stoppedProcess_dyadicCeilTime (Y k) τ T ω
      hYc.continuousAt.continuousWithinAt
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hconv
  have hY_lim (k : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (stoppedValue (Y k) τT ω) ∂P ≤ ENNReal.ofReal x := by
    calc ∫⁻ ω, ENNReal.ofReal (stoppedValue (Y k) τT ω) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (stoppedValue (Y k) (σ n) ω)) atTop ∂P :=
          lintegral_congr_ae ((hae_lim_step k).mono fun _ hω ↦ hω.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (stoppedValue (Y k) (σ n) ω) ∂P) atTop :=
          lintegral_liminf_le' (hmeas_step k)
      _ ≤ ENNReal.ofReal x :=
          Filter.liminf_le_of_frequently_le (Eventually.of_forall fun n ↦ hY_step k n).frequently
  have hmeas_Y (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (stoppedValue (Y k) τT ω)) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (hmeas_step k) (hae_lim_step k)
  have hae_Yk_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ ENNReal.ofReal (stoppedValue (Y k) τT ω)) atTop
        (𝓝 (ENNReal.ofReal (stoppedValue M τT ω))) := by
    filter_upwards [hM_loc.isLocalizingSequence_localSeq.tendsto_top] with ω htop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))] with k hk
    have hpos : (⊥ : WithTop ℝ≥0) < hM_loc.localSeq k ω :=
      lt_of_le_of_lt bot_le hk
    have hfin : τT ω ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top T))
    have hle : (τT ω).untopA ≤ (T : ℝ≥0) := by
      rw [WithTop.untopA_eq_untop hfin]
      exact WithTop.coe_le_coe.mp ((WithTop.coe_untop _ hfin).trans_le (min_le_left _ _))
    have hle_seq : ((τT ω).untopA : WithTop ℝ≥0) ≤ hM_loc.localSeq k ω :=
      (WithTop.coe_le_coe.mpr hle).trans hk.le
    dsimp only [stoppedValue, Y]
    rw [stoppedProcess_eq_of_le hle_seq, Set.indicator_of_mem hpos]
  calc ∫⁻ ω, ENNReal.ofReal (stoppedValue M τT ω) ∂P
      = ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal (stoppedValue (Y k) τT ω)) atTop ∂P :=
        lintegral_congr_ae (hae_Yk_tendsto.mono fun _ hω ↦ hω.liminf_eq.symm)
    _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (stoppedValue (Y k) τT ω) ∂P) atTop :=
        lintegral_liminf_le' hmeas_Y
    _ ≤ ENNReal.ofReal x :=
        Filter.liminf_le_of_frequently_le (Eventually.of_forall fun k ↦ hY_lim k).frequently

/-- **Lemma 3.1 (`\label{lem:budget-Y}`, `\eqref{eq:budget-Y}`, extended-real form)**:
for any admissible strategy `(c, π) ∈ 𝒜(x)` with `x ≥ 0` and any `𝔽`-stopping time
`τ : Ω → WithTop ℝ≥0` (not necessarily bounded),
`𝔼[∫_0^τ Y_s c_s ds] ≤ x`. -/
theorem budget_constraint_stoppingTime {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {r σ lam x : ℝ} (hx : 0 ≤ x) {c π : ℝ≥0 → Ω → ℝ}
    (hadm : IsAdmissible ℱ W P r σ lam x c π)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∫⁻ ω, ∫⁻ s in stoppingHorizonSet (τ ω),
      ENNReal.ofReal (martingaleDeflator r lam W s ω * c s ω) ∂nnvolume ∂P ≤
      ENNReal.ofReal x := by
  obtain ⟨hc, _, X, hX, hX_nn⟩ := hadm
  have hW := hX.2.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨H, hH, hM_eq⟩ := deflatedWealthPlusConsumption_eq_indist hc hX
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ x + hW.localItoIntegral H t ω
  let Ytilde : ℝ≥0 → Ω → ℝ := fun t ω ↦
    Real.exp (-r * (t : ℝ)) * hW.stochasticExp (fun _ _ ↦ -lam) t ω
  have hYtilde_proc := itoProcess_exp_mul
    (itoProcess_stochasticExp_const hW hX.2.ae_continuous_W (-lam)) (-r)
  have hindY : Ytilde ≡ᵐ[P] martingaleDeflator r lam W :=
    (hW.stochasticExp_const_indist hX.2.ae_continuous_W (-lam)).mono fun ω hω t ↦ by
      dsimp only [Ytilde, martingaleDeflator]; rw [hω t]
  have hYc_int := ae_integrableOn_mul_of_continuous hYtilde_proc.isStronglyPredictable_X
    hYtilde_proc.ae_continuous_X hc.1 (ae_integrableOn_of_locL1 hc)
  have hYc_int' : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ martingaleDeflator r lam W s ω * c s ω) (Ioc 0 T) nnvolume := by
    filter_upwards [hYc_int, hindY] with ω hi hω T
    exact (hi T).congr_fun (fun s _ ↦ by
      have hs := hω s; dsimp only [Ytilde] at hs; rw [← hs]) measurableSet_Ioc
  have hM_nn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ M t ω := by
    filter_upwards [hM_eq, hX_nn, hYc_int'] with ω hω hXω hiω t
    have h1 := hω t; dsimp only [M] at h1 ⊢
    rw [← h1]
    have hYpos := (martingaleDeflator_pos r lam W t ω).le
    have hterm1 : 0 ≤ martingaleDeflator r lam W t ω * X t ω := mul_nonneg hYpos (hXω t)
    have hterm2 : 0 ≤ ∫ s in Ioc 0 t, martingaleDeflator r lam W s ω * c s ω ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun s _ ↦
        mul_nonneg (martingaleDeflator_pos r lam W s ω).le (hc.2.1 s ω)
    linarith
  have hYtilde_nn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Ytilde t ω :=
    hindY.mono fun ω hω t ↦ by
      have ht := hω t; dsimp only [Ytilde] at ht ⊢; rw [ht]
      exact (martingaleDeflator_pos r lam W t ω).le
  have h_trunc (m : ℕ) :
      ∫⁻ ω, ∫⁻ s in stoppingHorizonSet (min ((m : ℝ≥0) : WithTop ℝ≥0) (τ ω)),
        ENNReal.ofReal (Ytilde s ω * c s ω) ∂nnvolume ∂P ≤
        ENNReal.ofReal x := by
    have hstep := lintegral_stoppedValue_nonneg_localItoIntegral_le
      hW hX.2.ae_continuous_W hH hx hM_nn hτ (m : ℝ≥0)
    refine le_trans (lintegral_mono_ae ?_) hstep
    filter_upwards [hM_eq, hX_nn, hYc_int', hindY] with ω hω hXω hiω hYω
    have hfin : min ((m : ℝ≥0) : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top (m : ℝ≥0)))
    let u : ℝ≥0 := (min ((m : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untop hfin
    have hu_eq : min ((m : ℝ≥0) : WithTop ℝ≥0) (τ ω) = (u : WithTop ℝ≥0) :=
      (WithTop.coe_untop _ hfin).symm
    rw [hu_eq, stoppingHorizonSet_coe, stoppedValue, hu_eq,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have hcongr_s : (∫⁻ s in Ioc 0 u, ENNReal.ofReal (Ytilde s ω * c s ω) ∂nnvolume) =
        ∫⁻ s in Ioc 0 u, ENNReal.ofReal (martingaleDeflator r lam W s ω * c s ω) ∂nnvolume := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      have hs := hYω s; rw [hs]
    rw [hcongr_s]
    have hInt_eq : (∫⁻ s in Ioc 0 u,
          ENNReal.ofReal (martingaleDeflator r lam W s ω * c s ω) ∂nnvolume) =
        ENNReal.ofReal (∫ s in Ioc 0 u, martingaleDeflator r lam W s ω * c s ω ∂nnvolume) :=
      (ofReal_integral_eq_lintegral_ofReal (hiω u)
        (.of_forall fun s ↦ mul_nonneg (martingaleDeflator_pos r lam W s ω).le (hc.2.1 s ω))).symm
    rw [hInt_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hω u
    rw [← h1]
    have hterm1 : 0 ≤ martingaleDeflator r lam W u ω * X u ω :=
      mul_nonneg (martingaleDeflator_pos r lam W u ω).le (hXω u)
    linarith
  have hYtilde_meas : Measurable (Function.uncurry Ytilde) :=
    (hYtilde_proc.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
  have hmeas_fn : Measurable (fun p : ℝ≥0 × Ω ↦
      ENNReal.ofReal (Ytilde p.1 p.2 * c p.1 p.2)) :=
    (hYtilde_meas.mul (hc.1.mono ℱ.predictable_le_prod).measurable).ennreal_ofReal
  have hmeas_inner (m : ℕ) :
      Measurable (fun ω ↦ ∫⁻ s in stoppingHorizonSet (min ((m : ℝ≥0) : WithTop ℝ≥0) (τ ω)),
        ENNReal.ofReal (Ytilde s ω * c s ω) ∂nnvolume) := by
    have hset_meas : MeasurableSet
        {p : ℝ≥0 × Ω | p.1 ∈ stoppingHorizonSet (min ((m : ℝ≥0) : WithTop ℝ≥0) (τ p.2))} := by
      have hτ_min : IsStoppingTime ℱ (fun ω ↦ min ((m : ℝ≥0) : WithTop ℝ≥0) (τ ω)) :=
        (isStoppingTime_const ℱ (m : ℝ≥0)).min hτ
      have h1 : MeasurableSet {p : ℝ≥0 × Ω | (0 : WithTop ℝ≥0) < (p.1 : WithTop ℝ≥0)} :=
        (measurableSet_Ioi (a := (0 : WithTop ℝ≥0))).preimage
          (WithTop.measurable_coe.comp measurable_fst)
      have h2 : MeasurableSet {p : ℝ≥0 × Ω |
          (p.1 : WithTop ℝ≥0) ≤ min ((m : ℝ≥0) : WithTop ℝ≥0) (τ p.2)} :=
        measurableSet_le (WithTop.measurable_coe.comp measurable_fst)
          (hτ_min.measurable'.comp measurable_snd)
      exact h1.inter h2
    have heq : (fun ω ↦ ∫⁻ s in stoppingHorizonSet (min ((m : ℝ≥0) : WithTop ℝ≥0) (τ ω)),
          ENNReal.ofReal (Ytilde s ω * c s ω) ∂nnvolume) =
        fun ω ↦ ∫⁻ s, {p : ℝ≥0 × Ω |
          p.1 ∈ stoppingHorizonSet (min ((m : ℝ≥0) : WithTop ℝ≥0) (τ p.2))}.indicator
            (fun p ↦ ENNReal.ofReal (Ytilde p.1 p.2 * c p.1 p.2)) (s, ω)
            ∂nnvolume := by
      ext ω
      rw [← lintegral_indicator (measurableSet_stoppingHorizonSet _)]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ stoppingHorizonSet (min ((m : ℝ≥0) : WithTop ℝ≥0) (τ ω))
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ _ from hs)]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ _ from hs)]
    rw [heq]
    exact (hmeas_fn.indicator hset_meas).lintegral_prod_left'
  have hmono : Monotone (fun (m : ℕ) ω ↦
      ∫⁻ s in stoppingHorizonSet (min ((m : ℝ≥0) : WithTop ℝ≥0) (τ ω)),
        ENNReal.ofReal (Ytilde s ω * c s ω) ∂nnvolume) := by
    intro m₁ m₂ hm ω
    exact lintegral_mono_set (stoppingHorizonSet_mono
      (min_le_min_right _ (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hm))))
  have hmeas_slice (ω : Ω) :
      Measurable (fun s ↦ ENNReal.ofReal (Ytilde s ω * c s ω)) :=
    hmeas_fn.comp (measurable_id.prodMk measurable_const)
  have hlim_inner (ω : Ω) :
      Tendsto (fun m : ℕ ↦
        ∫⁻ s in stoppingHorizonSet (min ((m : ℝ≥0) : WithTop ℝ≥0) (τ ω)),
          ENNReal.ofReal (Ytilde s ω * c s ω) ∂nnvolume)
        atTop
        (𝓝 (∫⁻ s in stoppingHorizonSet (τ ω),
          ENNReal.ofReal (Ytilde s ω * c s ω) ∂nnvolume)) := by
    let S (k : ℕ) : Set ℝ≥0 := stoppingHorizonSet (min ((k : ℝ≥0) : WithTop ℝ≥0) (τ ω))
    let f (s : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Ytilde s ω * c s ω)
    have hset_mono : Monotone S := fun m₁ m₂ hm ↦ stoppingHorizonSet_mono
      (min_le_min_right _ (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hm)))
    have h_eq : (fun m : ℕ ↦
        ∫⁻ s in stoppingHorizonSet (min ((m : ℝ≥0) : WithTop ℝ≥0) (τ ω)),
          ENNReal.ofReal (Ytilde s ω * c s ω) ∂nnvolume) =
        fun m : ℕ ↦ ∫⁻ s, (S m).indicator f s ∂nnvolume := by
      ext m; rw [lintegral_indicator (measurableSet_stoppingHorizonSet _)]
    rw [h_eq, ← lintegral_indicator (measurableSet_stoppingHorizonSet (τ ω))]
    have h_union : stoppingHorizonSet (τ ω) = ⋃ k : ℕ, S k := by
      ext s
      simp only [S, stoppingHorizonSet, mem_iUnion, Set.mem_ofPred_eq, le_min_iff,
        WithTop.coe_le_coe]
      refine ⟨fun ⟨hs0, hsτ⟩ ↦ ?_, fun ⟨k, hs0, _, hsτ⟩ ↦ ⟨hs0, hsτ⟩⟩
      obtain ⟨k, hk⟩ := exists_nat_ge (s : ℝ)
      exact ⟨k, hs0, by exact_mod_cast hk, hsτ⟩
    have h_union_ind : (stoppingHorizonSet (τ ω)).indicator f = ⨆ k : ℕ, (S k).indicator f := by
      rw [h_union]
      ext s
      simp only [iSup_apply]
      by_cases hs : s ∈ ⋃ k : ℕ, S k
      · rw [Set.indicator_of_mem hs]
        obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hs
        refine le_antisymm (le_iSup_of_le k₀ ?_) (iSup_le fun k ↦ Set.indicator_le_self _ _ s)
        rw [Set.indicator_of_mem hk₀]
      · rw [Set.indicator_of_notMem hs]
        symm
        simp only [ENNReal.iSup_eq_zero]
        intro k
        exact Set.indicator_of_notMem (fun hk ↦ hs (mem_iUnion.mpr ⟨k, hk⟩)) _
    rw [h_union_ind]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun m ↦ ((hmeas_slice ω).indicator (measurableSet_stoppingHorizonSet _)).aemeasurable)
      (Eventually.of_forall fun s m₁ m₂ hm ↦
        Set.indicator_le_indicator_of_subset (hset_mono hm) (fun _ ↦ zero_le) s)
      (Eventually.of_forall fun s ↦ ?_)
    simp only [iSup_apply]
    exact tendsto_atTop_iSup fun m₁ m₂ hm ↦
      Set.indicator_le_indicator_of_subset (hset_mono hm) (fun _ ↦ zero_le) s
  have h_tendsto_outer := lintegral_tendsto_of_tendsto_of_monotone (μ := P)
    (fun m ↦ (hmeas_inner m).aemeasurable)
    (Eventually.of_forall fun ω m₁ m₂ hm ↦ hmono hm ω)
    (Eventually.of_forall hlim_inner)
  have hcongr_outer : (∫⁻ ω, ∫⁻ s in stoppingHorizonSet (τ ω),
        ENNReal.ofReal (martingaleDeflator r lam W s ω * c s ω) ∂nnvolume ∂P) =
      ∫⁻ ω, ∫⁻ s in stoppingHorizonSet (τ ω),
        ENNReal.ofReal (Ytilde s ω * c s ω) ∂nnvolume ∂P := by
    refine lintegral_congr_ae (hindY.mono fun ω hω ↦ ?_)
    refine setLIntegral_congr_fun (measurableSet_stoppingHorizonSet (τ ω)) fun s _ ↦ ?_
    have hs := hω s; rw [hs]
  rw [hcongr_outer]
  exact le_of_tendsto' h_tendsto_outer h_trunc

/-- **Lemma 3.1 (`\label{lem:budget-Y}`, real-valued Bochner expectation form)**:
whenever the stopped deflated consumption integral `∫_0^τ Y_s c_s ds` is `P`-integrable
(in particular for every deterministic horizon `τ ≡ T`), `𝔼[∫_0^τ Y_s c_s ds] ≤ x`. -/
theorem budget_constraint_real {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {r σ lam x : ℝ} (hx : 0 ≤ x) {c π : ℝ≥0 → Ω → ℝ}
    (hadm : IsAdmissible ℱ W P r σ lam x c π)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hint : Integrable (fun ω ↦
      ∫ s in stoppingHorizonSet (τ ω), martingaleDeflator r lam W s ω * c s ω ∂nnvolume) P) :
    ∫ ω, (∫ s in stoppingHorizonSet (τ ω), martingaleDeflator r lam W s ω * c s ω ∂nnvolume) ∂P ≤
      x := by
  have hle := budget_constraint_stoppingTime hx hadm hτ
  have hnn_outer : 0 ≤ᵐ[P] fun ω ↦
      ∫ s in stoppingHorizonSet (τ ω), martingaleDeflator r lam W s ω * c s ω ∂nnvolume :=
    .of_forall fun ω ↦ setIntegral_nonneg (measurableSet_stoppingHorizonSet (τ ω)) fun s _ ↦
      mul_nonneg (martingaleDeflator_pos r lam W s ω).le (hadm.1.2.1 s ω)
  rw [← ENNReal.ofReal_le_ofReal_iff hx,
    ofReal_integral_eq_lintegral_ofReal hint hnn_outer]
  refine le_trans (lintegral_mono fun ω ↦ ?_) hle
  by_cases hloc : IntegrableOn (fun s ↦ martingaleDeflator r lam W s ω * c s ω)
      (stoppingHorizonSet (τ ω)) nnvolume
  · rw [ofReal_integral_eq_lintegral_ofReal hloc
      (.of_forall fun s ↦ mul_nonneg (martingaleDeflator_pos r lam W s ω).le (hadm.1.2.1 s ω))]
  · rw [integral_undef hloc, ENNReal.ofReal_zero]
    exact zero_le

end BudgetProof

end Papers.arxiv_2508_02596
