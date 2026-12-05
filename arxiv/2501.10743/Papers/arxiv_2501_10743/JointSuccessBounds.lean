module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songita Das, Gourab Ghatak, "Analysis of
   Age-Energy Trade-off in IoT Networks Using Stochastic Geometry", arXiv:2501.10743 (v1),
   https://arxiv.org/abs/2501.10743. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10743.OrderStatistics
public import Papers.arxiv_2501_10743.FadingIntegrals

/-!
# Joint Success Probability Bounds, Case A/C Analysis, and Trade-Offs (`arXiv:2501.10743v1`)

This module formalizes Section III (single-transmitter boundary $K \le 1$, Cases A–C, and
Theorems 1–3 for the Joint Success Probability bounds $\mu_{\phi,L}$ and $\mu_{\phi,U}$) and the
Section V transmit-power ($P_t$), slot-fraction ($\xi$), and linear vs. non-linear EH monotonicity
analysis from Songita Das and Gourab Ghatak, *"Analysis of Age-Energy Trade-off in IoT Networks
Using Stochastic Geometry"*, `arXiv:2501.10743v1`:

1. **Single-Transmitter Boundary ($K \le 1$) and Cases A & C (Section III)**:
   - On single-transmitter realizations (`s.count = 1`), interference power vanishes
     (`interferencePower_eq_zero_of_count_eq_one`) and harvested energy (`\eqref{eq1}`) reduces to
     the single exponential link (`linearHarvestedEnergy_eq_of_count_eq_one`), while the $K \ge 2$
     interference-bounded events in `jointSuccessProb`, `jointSuccessProbLower`, and
     `jointSuccessProbUpper` vanish when $K \le 1$ everywhere
     (`jointSuccessProb_eq_zero_of_count_le_one`, `jointSuccessProbLower_eq_zero_of_count_le_one`,
     `jointSuccessProbUpper_eq_zero_of_count_le_one`).
   - Case A ($P_r < P_{r,\min}$) and Case C ($P_{r,\max} < P_r$) under the spatial thresholds
     `minReceivedPower` and `maxReceivedPower` (`caseA_literal_impossible`,
     `caseC_literal_impossible`, `caseA_literal_zero`), fixed-threshold Case A vanishing
     (`caseA_threshold_zero`), and the Case C lower/upper bounds (`jointSuccessProbLowerCaseC`,
     `jointSuccessProbLowerCaseC_eq_zero_of_count_le_one`, `jointSuccessProb_caseC_sandwich`,
     `jointSuccessProbUpper_caseC_eq`).
2. **Conditional Spatial-Fading Expectations Given $K = k \ge 2$**:
   - Measurability and $[0, 1]$ bounds of `condFadingProbLower`, `condFadingProbUpper`, and
     `condFadingProbCaseC`, and expectation bridges over `diskSampleMeasure s₁ p.radius k`
     (`integral_diskSampleMeasure_condFadingProbLower`,
     `integral_diskSampleMeasure_condFadingProbUpper`,
     `integral_diskSampleMeasure_condFadingProbCaseC`).
3. **Theorems 1, 2, and 3 (`\eqref{theorem1eq}`, `\eqref{theoremUeq}`, `\eqref{theorem1eqC}`)**:
   - Literal (`paperJspLowerCaseB`, `paperJspUpper`, `paperJspLowerCaseC`) and repaired
     (`repairedJspLowerCaseB`, `repairedJspUpper`, `repairedJspLowerCaseC`) series-integral formulas
     with Erlang shape $m = k - 1$ and exact conditional order-statistic densities, discrepancy
     theorems (`erlangPDF_shape_k_ne_shape_sub_one`,
     `integral_triangle_prod_nearest_farthestCondPDF_lt_one`), `diskSampleMeasure` bridges, and
     global sandwich inequality (`repairedJsp_sandwich`).
4. **Section V Analytical Trade-Offs ($P_t$, $\xi$, and L-EH vs. NL-EH)**:
   - SIR invariance and JSP monotonicity with respect to $P_t > 0$ (`sir_withTxPower_eq`,
     `minSir_withTxPower_eq`, `maxSir_withTxPower_eq`, `jointSuccessProb_withTxPower_mono`,
     `repairedJspLowerCaseB_withTxPower_mono`, `repairedJspLowerCaseC_withTxPower_mono`,
     `repairedJspUpper_withTxPower_mono`).
   - Strict monotonicity of `requiredRate` and `sirThreshold` in $\xi \in (0, 1)$
     (`requiredRate_strictMono_slotFraction`, `sirThreshold_strictMono_slotFraction`),
     monotonicity of `linearHarvestedEnergy` in $\xi$, and linear-EH dominance over non-linear EH
     (`jointSuccessProbNonlinear_le_jointSuccessProb`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_10743

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology Nat

/-! ### Section III: Single-Transmitter / Interference-Free Boundary ($K \le 1$) -/

/-- In the single-transmitter regime ($K = 1$), the aggregate interference power vanishes. -/
theorem interferencePower_eq_zero_of_count_eq_one (p : NetworkParams) (s : FadingDiskState)
    (h1 : s.count = 1) :
    interferencePower p s (by omega) = 0 := by
  rw [interferencePower_def]
  have hemp : (Finset.univ.erase (nearestIdx s (by omega)) : Finset (Fin s.count)) = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, h1]
  rw [hemp, Finset.sum_empty, mul_zero]

/-- In the single-transmitter regime ($K = 1$), the exact linear harvested energy (`\eqref{eq1}`)
reduces to $\eta \xi \tau P_t g_1 d_1^{-\alpha}$ with zero interference contribution. -/
theorem linearHarvestedEnergy_eq_of_count_eq_one (p : NetworkParams) (s : FadingDiskState)
    (h1 : s.count = 1) :
    linearHarvestedEnergy p s (by omega) =
      p.efficiency * p.slotFraction * p.slotDuration *
        (p.txPower * s.fadingGains (nearestIdx s (by omega)) *
          (nearestDist s (by omega)) ^ (-p.pathLoss)) := by
  rw [linearHarvestedEnergy_def, totalReceivedPower_def,
    interferencePower_eq_zero_of_count_eq_one p s h1, add_zero, signalPower_def]

/-- Single-transmitter boundary ($K \le 1$, Section III): when a random state satisfies $K \le 1$
everywhere, the $K \ge 2$ interference-bounded event in `jointSuccessProbLower` is empty and has
probability $0$. -/
theorem jointSuccessProbLower_eq_zero_of_count_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {state : Ω → FadingDiskState} (p : NetworkParams)
    (hle : ∀ ω, (state ω).count ≤ 1) :
    jointSuccessProbLower P state p = 0 := by
  rw [jointSuccessProbLower_def]
  have hemp : {ω | ∃ h : 2 ≤ (state ω).count,
      p.energyThreshold < minHarvestedEnergy p (state ω) (by omega) ∧
        sirThreshold p < minSir p (state ω) (by omega)} = ∅ := by
    ext ω
    simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_exists]
    intro h2
    exact False.elim (by have := hle ω; omega)
  rw [hemp, measureReal_empty]

/-- Single-transmitter boundary ($K \le 1$, Section III): when a random state satisfies $K \le 1$
everywhere, the $K \ge 2$ interference-bounded event in `jointSuccessProbUpper` is empty and has
probability $0$. -/
theorem jointSuccessProbUpper_eq_zero_of_count_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {state : Ω → FadingDiskState} (p : NetworkParams)
    (hle : ∀ ω, (state ω).count ≤ 1) :
    jointSuccessProbUpper P state p = 0 := by
  rw [jointSuccessProbUpper_def]
  have hemp : {ω | ∃ h : 2 ≤ (state ω).count,
      p.energyThreshold < maxHarvestedEnergy p (state ω) (by omega) ∧
        sirThreshold p < maxSir p (state ω) (by omega)} = ∅ := by
    ext ω
    simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_exists]
    intro h2
    exact False.elim (by have := hle ω; omega)
  rw [hemp, measureReal_empty]

/-- Single-transmitter boundary ($K \le 1$, Section III): when a random state satisfies $K \le 1$
everywhere, the $K \ge 2$ interference-bounded event in `jointSuccessProb` is empty and has
probability $0$. -/
theorem jointSuccessProb_eq_zero_of_count_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {state : Ω → FadingDiskState} (p : NetworkParams)
    (hle : ∀ ω, (state ω).count ≤ 1) :
    jointSuccessProb P state p = 0 := by
  rw [jointSuccessProb_def]; convert measureReal_empty (μ := P) using 2
  ext ω; exact iff_of_false (fun ⟨h2, _⟩ ↦ by have := hle ω; omega) id

/-! ### Section III: Case A ($P_r < P_{r,\min}$) and Case C ($P_{r,\max} < P_r$) -/

/-- Under the spatial definitions of `minReceivedPower` and `totalReceivedPower`, the Case A
inequality $P_r < P_{r,\min}$ never holds on any valid disk realization. -/
theorem caseA_literal_impossible {p : NetworkParams} (hp : p.IsPositive)
    {s : FadingDiskState} (hs : s.InDisk p.radius) (h : 0 < s.count) :
    ¬ (totalReceivedPower p s h < minReceivedPower p s h) :=
  not_lt.mpr (minReceivedPower_le_totalReceivedPower hp hs h)

/-- Under the spatial definitions of `totalReceivedPower` and `maxReceivedPower`, the Case C
inequality $P_{r,\max} < P_r$ never holds on any valid disk realization. -/
theorem caseC_literal_impossible {p : NetworkParams} (hp : p.IsPositive)
    {s : FadingDiskState} (hs : s.InDisk p.radius) (h : 0 < s.count) :
    ¬ (maxReceivedPower p s h < totalReceivedPower p s h) :=
  not_lt.mpr (totalReceivedPower_le_maxReceivedPower hp hs h)

/-- Section III (Case A, lines 331–332): under the literal piecewise non-linear harvesting rule
`\eqref{e2_lower}`, the Case A event $P_r < P_{r,\min}$ yields zero harvested energy and hence has
zero joint success probability whenever $E_{\mathrm{th}} > 0$. -/
theorem caseA_literal_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {state : Ω → FadingDiskState} {p : NetworkParams} (hp : p.IsPositive) :
    P.real {ω | ∃ h : 2 ≤ (state ω).count,
      totalReceivedPower p (state ω) (by omega) < minReceivedPower p (state ω) (by omega) ∧
      p.energyThreshold < nonlinearHarvestedEnergyLiteral p (state ω) (by omega) ∧
      sirThreshold p < sir p (state ω) (by omega)} = 0 := by
  have hEth : 0 < p.energyThreshold := hp.2.2.2.2.2.2.2.2.2.2.2
  have hemp : {ω | ∃ h : 2 ≤ (state ω).count,
      totalReceivedPower p (state ω) (by omega) < minReceivedPower p (state ω) (by omega) ∧
      p.energyThreshold < nonlinearHarvestedEnergyLiteral p (state ω) (by omega) ∧
      sirThreshold p < sir p (state ω) (by omega)} = ∅ := by
    ext ω
    simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro h2 hlt hE _
    rw [nonlinearHarvestedEnergyLiteral_def, ite_eq_left hlt] at hE
    linarith
  rw [hemp, measureReal_empty]

/-- Section III (Case A under fixed sensitivity threshold): when $P_r < P_{\mathrm{sens}}$, the
fixed-threshold non-linear circuit model `nonlinearHarvestedEnergyThreshold` harvests zero energy,
so the joint success event on $\{P_r < P_{\mathrm{sens}}\}$ has probability $0$ when
$E_{\mathrm{th}} > 0$. -/
theorem caseA_threshold_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {state : Ω → FadingDiskState} {p : NetworkParams} (hp : p.IsPositive) (pSens pSat : ℝ) :
    P.real {ω | ∃ h : 2 ≤ (state ω).count,
      totalReceivedPower p (state ω) (by omega) < pSens ∧
      p.energyThreshold <
        nonlinearHarvestedEnergyThreshold p pSens pSat (state ω) (by omega) ∧
      sirThreshold p < sir p (state ω) (by omega)} = 0 := by
  have hEth : 0 < p.energyThreshold := hp.2.2.2.2.2.2.2.2.2.2.2
  have hemp : {ω | ∃ h : 2 ≤ (state ω).count,
      totalReceivedPower p (state ω) (by omega) < pSens ∧
      p.energyThreshold <
        nonlinearHarvestedEnergyThreshold p pSens pSat (state ω) (by omega) ∧
      sirThreshold p < sir p (state ω) (by omega)} = ∅ := by
    ext ω
    simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro h2 hlt hE _
    rw [nonlinearHarvestedEnergyThreshold_def, ite_eq_left hlt] at hE
    linarith
  rw [hemp, measureReal_empty]

/-- Case C Joint Success Probability lower bound (`arXiv:2501.10743v1`, Section III, Theorem 3):
$\mathbb{P}[E_1^{j,\max} > E_{\mathrm{th}}, \Upsilon_1^{j,\min} > \beta]$ on realizations with at
least two transmitters. -/
def jointSuccessProbLowerCaseC {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) : ℝ :=
  P.real {ω | ∃ h : 2 ≤ (state ω).count,
    p.energyThreshold < maxHarvestedEnergy p (state ω) (by omega) ∧
      sirThreshold p < minSir p (state ω) (by omega)}

/-- Definitional equation for `jointSuccessProbLowerCaseC`. -/
lemma jointSuccessProbLowerCaseC_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) :
    jointSuccessProbLowerCaseC P state p = P.real {ω | ∃ h : 2 ≤ (state ω).count,
      p.energyThreshold < maxHarvestedEnergy p (state ω) (by omega) ∧
        sirThreshold p < minSir p (state ω) (by omega)} := rfl

/-- Single-transmitter boundary ($K \le 1$, Section III): when a random state satisfies $K \le 1$
everywhere, the $K \ge 2$ interference-bounded event in `jointSuccessProbLowerCaseC` is empty and
has probability $0$. -/
theorem jointSuccessProbLowerCaseC_eq_zero_of_count_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {state : Ω → FadingDiskState} (p : NetworkParams)
    (hle : ∀ ω, (state ω).count ≤ 1) :
    jointSuccessProbLowerCaseC P state p = 0 := by
  rw [jointSuccessProbLowerCaseC_def]; convert measureReal_empty (μ := P) using 2
  ext ω; exact iff_of_false (fun ⟨h2, _⟩ ↦ by have := hle ω; omega) id

/-- Section III pathwise ordering of Case B lower, Case C lower, and upper JSP bounds for any
disk-supported state under a finite measure `P`:
$\mu_{\phi,L}^{\mathrm{Case\,B}} \le \mu_{\phi,L}^{\mathrm{Case\,C}} \le \mu_{\phi,U}$. -/
theorem jointSuccessProb_caseC_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams} (hp : p.IsPositive)
    (hdisk : ∀ ω, (state ω).InDisk p.radius) :
    jointSuccessProbLower P state p ≤ jointSuccessProbLowerCaseC P state p ∧
      jointSuccessProbLowerCaseC P state p ≤ jointSuccessProbUpper P state p := by
  constructor
  · rw [jointSuccessProbLower_def, jointSuccessProbLowerCaseC_def]
    refine measureReal_mono fun ω ⟨h2, hE, hS⟩ ↦ ⟨h2, ?_, hS⟩
    exact hE.trans_le ((minHarvestedEnergy_le_linearHarvestedEnergy hp (hdisk ω) (by omega)).trans
      (linearHarvestedEnergy_le_maxHarvestedEnergy hp (hdisk ω) (by omega)))
  · rw [jointSuccessProbLowerCaseC_def, jointSuccessProbUpper_def]
    refine measureReal_mono fun ω ⟨h2, hE, hS⟩ ↦ ⟨h2, hE, ?_⟩
    exact hS.trans_le ((minSir_le_sir hp (hdisk ω) h2).trans (sir_le_maxSir hp (hdisk ω) h2))

/-- Section III (Case C upper bound, line 389): pairing `maxHarvestedEnergy` with `maxSir`
coincides with `jointSuccessProbUpper` (Theorem 2). -/
theorem jointSuccessProbUpper_caseC_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) :
    P.real {ω | ∃ h : 2 ≤ (state ω).count,
      p.energyThreshold < maxHarvestedEnergy p (state ω) (by omega) ∧
        sirThreshold p < maxSir p (state ω) (by omega)} =
      jointSuccessProbUpper P state p := rfl

/-! ### Conditional Fading Success Probabilities Given Distances $(d_1, d_K)$ and $m$ Interferers -/

/-- Conditional lower-bound fading success probability given distances $(d_1, d_K)$ and $m$
interferers under `(expMeasure 1).prod (gammaMeasure (m : ℝ) 1)`. -/
def condFadingProbLower (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) : ℝ :=
  ((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real
    {q : ℝ × ℝ |
      p.energyThreshold < minHarvestedEnergyRadial p d₁ dK q.1 q.2 ∧
        sirThreshold p < minSirRadial q.1 q.2}

/-- Definitional equation for `condFadingProbLower`. -/
lemma condFadingProbLower_def (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) :
    condFadingProbLower p m d₁ dK =
      ((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real
        {q : ℝ × ℝ |
          p.energyThreshold < minHarvestedEnergyRadial p d₁ dK q.1 q.2 ∧
            sirThreshold p < minSirRadial q.1 q.2} := rfl

/-- Conditional upper-bound fading success probability given distances $(d_1, d_K)$ and $m$
interferers under `(expMeasure 1).prod (gammaMeasure (m : ℝ) 1)`. -/
def condFadingProbUpper (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) : ℝ :=
  ((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real
    {q : ℝ × ℝ |
      p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
        sirThreshold p < maxSirRadial p d₁ dK q.1 q.2}

/-- Definitional equation for `condFadingProbUpper`. -/
lemma condFadingProbUpper_def (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) :
    condFadingProbUpper p m d₁ dK =
      ((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real
        {q : ℝ × ℝ |
          p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
            sirThreshold p < maxSirRadial p d₁ dK q.1 q.2} := rfl

/-- Conditional Case C fading success probability given nearest distance $d_1$ and $m$
interferers under `(expMeasure 1).prod (gammaMeasure (m : ℝ) 1)`. -/
def condFadingProbCaseC (p : NetworkParams) (m : ℕ) (d₁ : ℝ) : ℝ :=
  ((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real
    {q : ℝ × ℝ |
      p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
        sirThreshold p < minSirRadial q.1 q.2}

/-- Definitional equation for `condFadingProbCaseC`. -/
lemma condFadingProbCaseC_def (p : NetworkParams) (m : ℕ) (d₁ : ℝ) :
    condFadingProbCaseC p m d₁ =
      ((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real
        {q : ℝ × ℝ |
          p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
            sirThreshold p < minSirRadial q.1 q.2} := rfl

/-- Joint measurability of `Function.uncurry (condFadingProbLower p m)`. -/
theorem measurable_uncurry_condFadingProbLower (p : NetworkParams) {m : ℕ} (hm : 1 ≤ m) :
    Measurable (Function.uncurry (condFadingProbLower p m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {x | p.energyThreshold < minHarvestedEnergyRadial p x.1.1 x.1.2 x.2.1 x.2.2 ∧
      sirThreshold p < minSirRadial x.2.1 x.2.2}
  have h1 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.1 ^ (-p.pathLoss)) :=
    (measurable_fst.comp measurable_fst).pow_const _
  have h2 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.2 ^ (-p.pathLoss)) :=
    (measurable_snd.comp measurable_fst).pow_const _
  have h3 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.2.1) :=
    measurable_fst.comp measurable_snd
  have h4 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.2.2) :=
    measurable_snd.comp measurable_snd
  have hS : MeasurableSet S := by
    dsimp only [S]
    simp_rw [minHarvestedEnergyRadial_def, minSirRadial_def]
    exact (measurableSet_lt measurable_const
      (measurable_const.mul ((h3.mul h1).add (h2.mul h4)))).inter
      (measurableSet_lt measurable_const (h3.div h4))
  have hfn : Function.uncurry (condFadingProbLower p m) =
      fun d : ℝ × ℝ ↦ (((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)) (Prod.mk d ⁻¹' S)).toReal :=
    rfl
  rw [hfn]
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

/-- Joint measurability of `Function.uncurry (condFadingProbUpper p m)`. -/
theorem measurable_uncurry_condFadingProbUpper (p : NetworkParams) {m : ℕ} (hm : 1 ≤ m) :
    Measurable (Function.uncurry (condFadingProbUpper p m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {x | p.energyThreshold < maxHarvestedEnergyRadial p x.1.1 x.2.1 x.2.2 ∧
      sirThreshold p < maxSirRadial p x.1.1 x.1.2 x.2.1 x.2.2}
  have h1 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.1 ^ (-p.pathLoss)) :=
    (measurable_fst.comp measurable_fst).pow_const _
  have h2 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.2 ^ (-p.pathLoss)) :=
    (measurable_snd.comp measurable_fst).pow_const _
  have h3 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.2.1) :=
    measurable_fst.comp measurable_snd
  have h4 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.2.2) :=
    measurable_snd.comp measurable_snd
  have hS : MeasurableSet S := by
    dsimp only [S]
    simp_rw [maxHarvestedEnergyRadial_def, maxSirRadial_def]
    exact (measurableSet_lt measurable_const
      (measurable_const.mul ((h3.mul h1).add (h1.mul h4)))).inter
      (measurableSet_lt measurable_const ((h3.mul h1).div (h2.mul h4)))
  have hfn : Function.uncurry (condFadingProbUpper p m) =
      fun d : ℝ × ℝ ↦ (((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)) (Prod.mk d ⁻¹' S)).toReal :=
    rfl
  rw [hfn]
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

/-- Measurability of `condFadingProbCaseC p m`. -/
theorem measurable_condFadingProbCaseC (p : NetworkParams) {m : ℕ} (hm : 1 ≤ m) :
    Measurable (condFadingProbCaseC p m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  let S : Set (ℝ × (ℝ × ℝ)) :=
    {x | p.energyThreshold < maxHarvestedEnergyRadial p x.1 x.2.1 x.2.2 ∧
      sirThreshold p < minSirRadial x.2.1 x.2.2}
  have h1 : Measurable (fun x : ℝ × (ℝ × ℝ) ↦ x.1 ^ (-p.pathLoss)) :=
    measurable_fst.pow_const _
  have h3 : Measurable (fun x : ℝ × (ℝ × ℝ) ↦ x.2.1) :=
    measurable_fst.comp measurable_snd
  have h4 : Measurable (fun x : ℝ × (ℝ × ℝ) ↦ x.2.2) :=
    measurable_snd.comp measurable_snd
  have hS : MeasurableSet S := by
    dsimp only [S]
    simp_rw [maxHarvestedEnergyRadial_def, minSirRadial_def]
    exact (measurableSet_lt measurable_const
      (measurable_const.mul ((h3.mul h1).add (h1.mul h4)))).inter
      (measurableSet_lt measurable_const (h3.div h4))
  have hfn : condFadingProbCaseC p m =
      fun d₁ : ℝ ↦ (((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)) (Prod.mk d₁ ⁻¹' S)).toReal :=
    rfl
  rw [hfn]
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

/-- Nonnegativity and unit upper bound for `condFadingProbLower`, `condFadingProbUpper`, and
`condFadingProbCaseC`. -/
theorem condFadingProb_bounds (p : NetworkParams) {m : ℕ} (hm : 1 ≤ m) (d₁ dK : ℝ) :
    0 ≤ condFadingProbLower p m d₁ dK ∧ condFadingProbLower p m d₁ dK ≤ 1 ∧
      0 ≤ condFadingProbUpper p m d₁ dK ∧ condFadingProbUpper p m d₁ dK ≤ 1 ∧
      0 ≤ condFadingProbCaseC p m d₁ ∧ condFadingProbCaseC p m d₁ ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  exact ⟨measureReal_nonneg, measureReal_le_one, measureReal_nonneg, measureReal_le_one,
    measureReal_nonneg, measureReal_le_one⟩

/-! ### Conditional Given-$K=k$ Spatial-Fading Expectations Over `diskSampleMeasure` -/

private lemma integrable_diskSampleMeasure_of_uncurry {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 2 ≤ k)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hb : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) :
    Integrable (fun z ↦ f (nearestOfVec s₁ (by omega) z) (farthestOfVec s₁ (by omega) z))
      (diskSampleMeasure s₁ R k) := by
  let _ : IsProbabilityMeasure (diskSampleMeasure s₁ R k) :=
    isProbabilityMeasure_diskSampleMeasure hR s₁ k
  have hk0 : 0 < k := by omega
  have hm : Measurable (fun z : Fin k → EuclideanSpace ℝ (Fin 2) ↦
      f (nearestOfVec s₁ hk0 z) (farthestOfVec s₁ hk0 z)) :=
    hf.comp ((measurable_nearestOfVec s₁ hk0).prodMk (measurable_farthestOfVec s₁ hk0))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (hb _ _).1]
  exact (hb _ _).2

private lemma integrable_diskSampleMeasure_of_nearest {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 2 ≤ k)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Integrable (fun z ↦ g (nearestOfVec s₁ (by omega) z))
      (diskSampleMeasure s₁ R k) := by
  let _ : IsProbabilityMeasure (diskSampleMeasure s₁ R k) :=
    isProbabilityMeasure_diskSampleMeasure hR s₁ k
  have hk0 : 0 < k := by omega
  have hm : Measurable (fun z : Fin k → EuclideanSpace ℝ (Fin 2) ↦
      g (nearestOfVec s₁ hk0 z)) :=
    hg.comp (measurable_nearestOfVec s₁ hk0)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (hb _).1]
  exact (hb _).2

private lemma ae_nearest_pos_and_le_farthest {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 2 ≤ k)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ z ∂diskSampleMeasure s₁ R k,
      0 < nearestOfVec s₁ (by omega) z ∧
        nearestOfVec s₁ (by omega) z ≤ farthestOfVec s₁ (by omega) z := by
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ R) :=
    ProbabilityTheory.isProbabilityMeasure_uniformDiskMeasure s₁ hR
  have hk0 : 0 < k := by omega
  have hae : ∀ᵐ z ∂diskSampleMeasure s₁ R k, ∀ i : Fin k,
      0 < dist s₁ (z i) ∧ dist s₁ (z i) ≤ R := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin k ↦ uniformDiskMeasure s₁ R) i
      ).quasiMeasurePreserving.ae (ae_pos_and_le_uniformDiskMeasure hR s₁)
  filter_upwards [hae] with z hz
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk0)) (fun j ↦ dist s₁ (z j))
  have hpos : 0 < nearestOfVec s₁ hk0 z := by
    rw [nearestOfVec_eq_inf', hi₀]
    exact (hz i₀).1
  exact ⟨hpos, nearestOfVec_le_farthestOfVec s₁ hk0 z⟩

/-- Given $K = k \ge 2$ i.i.d. uniform transmitters in $\mathcal{B}(s_1, R)$, the spatial average
of `condFadingProbLower p (k - 1)` over the nearest and farthest distances equals the triangle
order-statistic integral of $(R_1 + R_2) f_{d_1, d_K \mid K=k}(r_1, r_K)$. -/
theorem integral_diskSampleMeasure_condFadingProbLower {p : NetworkParams} (hp : p.IsPositive)
    {k : ℕ} (hk : 2 ≤ k) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, condFadingProbLower p (k - 1)
        (nearestOfVec s₁ (by omega) z) (farthestOfVec s₁ (by omega) z)
        ∂diskSampleMeasure s₁ p.radius k =
      ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
        (r1Integral p (k - 1) r₁ rK + r2Integral p (k - 1) r₁ rK) *
          jointOrderStatCondPDF p.radius k r₁ rK := by
  have hR : 0 < p.radius := hp.2.1
  have hm : 1 ≤ k - 1 := by omega
  rw [integral_nearest_farthest_uniformDiskMeasure hR hk s₁
    (measurable_uncurry_condFadingProbLower p hm)
    (C := 1) (fun x y ↦ by
      have hb := condFadingProb_bounds p hm x y
      rw [abs_of_nonneg hb.1]
      exact hb.2.1)]
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun r₁ hr₁ ↦ ?_
  rw [intervalIntegral.integral_of_le hr₁.2, intervalIntegral.integral_of_le hr₁.2]
  refine setIntegral_congr_fun measurableSet_Ioc fun rK hrK ↦ ?_
  rw [condFadingProbLower_def,
    fadingProbLower_eq_r1_add_r2 hp hm hr₁.1 (hr₁.1.trans hrK.1)]

/-- Given $K = k \ge 2$ i.i.d. uniform transmitters in $\mathcal{B}(s_1, R)$, the spatial average
of `condFadingProbUpper p (k - 1)` over the nearest and farthest distances equals the triangle
order-statistic integral of $(R_3 + R_4) f_{d_1, d_K \mid K=k}(r_1, r_K)$. -/
theorem integral_diskSampleMeasure_condFadingProbUpper {p : NetworkParams} (hp : p.IsPositive)
    {k : ℕ} (hk : 2 ≤ k) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, condFadingProbUpper p (k - 1)
        (nearestOfVec s₁ (by omega) z) (farthestOfVec s₁ (by omega) z)
        ∂diskSampleMeasure s₁ p.radius k =
      ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
        (r3Integral p (k - 1) r₁ rK + r4Integral p (k - 1) r₁ rK) *
          jointOrderStatCondPDF p.radius k r₁ rK := by
  have hR : 0 < p.radius := hp.2.1
  have hm : 1 ≤ k - 1 := by omega
  rw [integral_nearest_farthest_uniformDiskMeasure hR hk s₁
    (measurable_uncurry_condFadingProbUpper p hm)
    (C := 1) (fun x y ↦ by
      have hb := condFadingProb_bounds p hm x y
      rw [abs_of_nonneg hb.2.2.1]
      exact hb.2.2.2.1)]
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun r₁ hr₁ ↦ ?_
  rw [intervalIntegral.integral_of_le hr₁.2, intervalIntegral.integral_of_le hr₁.2]
  refine setIntegral_congr_fun measurableSet_Ioc fun rK hrK ↦ ?_
  rw [condFadingProbUpper_def,
    fadingProbUpper_eq_r3_add_r4 hp hm hr₁.1 (hr₁.1.trans hrK.1)]

/-- Given $K = k \ge 2$ i.i.d. uniform transmitters in $\mathcal{B}(s_1, R)$, the spatial average
of `condFadingProbCaseC p (k - 1)` over the nearest distance $d_1$ equals the marginal
order-statistic integral of $(R_5 + R_6) f_{d_1 \mid K=k}(r_1)$. -/
theorem integral_diskSampleMeasure_condFadingProbCaseC {p : NetworkParams} (hp : p.IsPositive)
    {k : ℕ} (hk : 2 ≤ k) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, condFadingProbCaseC p (k - 1) (nearestOfVec s₁ (by omega) z)
        ∂diskSampleMeasure s₁ p.radius k =
      ∫ r₁ in (0 : ℝ)..p.radius,
        (r5Integral p (k - 1) r₁ + r6Integral p (k - 1) r₁) *
          nearestDistCondGivenCountPDF p.radius k r₁ := by
  have hR : 0 < p.radius := hp.2.1
  have hm : 1 ≤ k - 1 := by omega
  rw [integral_nearest_uniformDiskMeasure hR hk s₁
    (measurable_condFadingProbCaseC p hm)
    (C := 1) (fun x ↦ by
      have hb := condFadingProb_bounds p hm x x
      rw [abs_of_nonneg hb.2.2.2.2.1]
      exact hb.2.2.2.2.2)]
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun r₁ hr₁ ↦ ?_
  rw [condFadingProbCaseC_def, fadingProbCaseC_eq_r5_add_r6 hp hm hr₁.1]

/-! ### Poisson Count PMF and Theorems 1, 2, and 3 -/

/-- Explicit Poisson($\lambda \pi R^2$) probability mass
$f_K(k) = e^{-\lambda \pi R^2} \frac{(\lambda \pi R^2)^k}{k!}$. -/
def diskPoissonPMF (lam R : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(lam * Real.pi * R ^ 2)) * (lam * Real.pi * R ^ 2) ^ k / (k ! : ℝ)

/-- Definitional equation for `diskPoissonPMF`. -/
lemma diskPoissonPMF_def (lam R : ℝ) (k : ℕ) :
    diskPoissonPMF lam R k =
      Real.exp (-(lam * Real.pi * R ^ 2)) * (lam * Real.pi * R ^ 2) ^ k / (k ! : ℝ) := rfl

/-- `diskPoissonPMF lam R k` agrees with `(poissonMeasure (diskMeanNNReal lam R)).real {k}`
for `0 ≤ lam`. -/
theorem diskPoissonPMF_eq_poissonMeasure {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) (k : ℕ) :
    diskPoissonPMF lam R k = (poissonMeasure (diskMeanNNReal lam R)).real {k} := by
  rw [diskPoissonPMF_def, poissonMeasure_real_singleton, coe_diskMeanNNReal hlam R]

/-- Nonnegativity of `diskPoissonPMF lam R k` for `0 ≤ lam`. -/
theorem diskPoissonPMF_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) (k : ℕ) :
    0 ≤ diskPoissonPMF lam R k := by
  rw [diskPoissonPMF_def]; positivity

/-- Summability of `diskPoissonPMF lam R` restricted to $k \ge 2$ for `0 ≤ lam`. -/
theorem summable_diskPoissonPMF_ge_two {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) :
    Summable (fun k : ℕ ↦ if 2 ≤ k then diskPoissonPMF lam R k else 0) := by
  set μ : ℝ := lam * Real.pi * R ^ 2
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hsum : Summable (fun k : ℕ ↦ Real.exp (-μ) * (μ ^ k / (k ! : ℝ))) :=
    (Real.summable_pow_div_factorial μ).mul_left (Real.exp (-μ))
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsum
  · split_ifs
    · exact diskPoissonPMF_nonneg hlam R k
    · exact le_rfl
  · split_ifs
    · rw [diskPoissonPMF_def, mul_div_assoc]
    · positivity

/-- The Poisson($\lambda \pi R^2$) probability mass over $k \ge 2$ sums to
$1 - (1 + \lambda \pi R^2) e^{-\lambda \pi R^2}$. -/
theorem hasSum_diskPoissonPMF_ge_two {lam R : ℝ} :
    HasSum (fun k : ℕ ↦ if 2 ≤ k then diskPoissonPMF lam R k else 0)
      (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) := by
  set μ : ℝ := lam * Real.pi * R ^ 2
  have hser0 := NormedSpace.expSeries_div_hasSum_exp μ
  rw [← Real.exp_eq_exp_ℝ] at hser0
  have hexp : HasSum (fun k : ℕ ↦ diskPoissonPMF lam R k) 1 := by
    have h1 := hser0.mul_left (Real.exp (-μ))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    convert h1 using 1
    ext k
    simp [diskPoissonPMF_def, μ, mul_div_assoc]
  have h01 : HasSum (fun k : ℕ ↦ if k < 2 then diskPoissonPMF lam R k else 0)
      ((1 + μ) * Real.exp (-μ)) := by
    have hfin : (1 + μ) * Real.exp (-μ) =
        ∑ k ∈ Finset.range 2, (if k < 2 then diskPoissonPMF lam R k else 0) := by
      simp [Finset.sum_range_succ, diskPoissonPMF_def, μ]
      ring
    rw [hfin]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact ite_eq_right hk
  convert hexp.sub h01 using 1
  ext k
  by_cases hk : 2 ≤ k
  · have hlt : ¬(k < 2) := by omega
    simp [hk, hlt]
  · have hlt : k < 2 := by omega
    simp [hk, hlt]

/-- Literal Theorem 1 display formula (`\eqref{theorem1eq}` in `arXiv:2501.10743v1`), written
with the product of `paperNearestDistPDF` and `paperFarthestDistPDF` over the triangle
$0 \le r_1 \le r_K \le R$ and Erlang shape $k$ inside $R_1$ and $R_2$. -/
def paperJspLowerCaseB (p : NetworkParams) : ℝ :=
  ∑' k : ℕ,
    if 2 ≤ k then
      diskPoissonPMF p.lam p.radius k *
        ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
          (r1Integral p k r₁ rK + r2Integral p k r₁ rK) *
            paperNearestDistPDF p.lam p.radius r₁ *
            paperFarthestDistPDF p.lam p.radius rK
    else 0

/-- Definitional equation for `paperJspLowerCaseB`. -/
lemma paperJspLowerCaseB_def (p : NetworkParams) :
    paperJspLowerCaseB p =
      ∑' k : ℕ,
        if 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
              (r1Integral p k r₁ rK + r2Integral p k r₁ rK) *
                paperNearestDistPDF p.lam p.radius r₁ *
                paperFarthestDistPDF p.lam p.radius rK
        else 0 := rfl

/-- Literal Theorem 2 display formula (`\eqref{theoremUeq}` in `arXiv:2501.10743v1`), written
with the product of `paperNearestDistPDF` and `paperFarthestDistPDF` over the triangle
$0 \le r_1 \le r_K \le R$ and Erlang shape $k$ inside $R_3$ and $R_4$. -/
def paperJspUpper (p : NetworkParams) : ℝ :=
  ∑' k : ℕ,
    if 2 ≤ k then
      diskPoissonPMF p.lam p.radius k *
        ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
          (r3Integral p k r₁ rK + r4Integral p k r₁ rK) *
            paperNearestDistPDF p.lam p.radius r₁ *
            paperFarthestDistPDF p.lam p.radius rK
    else 0

/-- Definitional equation for `paperJspUpper`. -/
lemma paperJspUpper_def (p : NetworkParams) :
    paperJspUpper p =
      ∑' k : ℕ,
        if 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
              (r3Integral p k r₁ rK + r4Integral p k r₁ rK) *
                paperNearestDistPDF p.lam p.radius r₁ *
                paperFarthestDistPDF p.lam p.radius rK
        else 0 := rfl

/-- Literal Theorem 3 display formula (`\eqref{theorem1eqC}` in `arXiv:2501.10743v1`), written
with `paperNearestDistPDF` over $[0, R]$ and Erlang shape $k$ inside $R_5$ and $R_6$. -/
def paperJspLowerCaseC (p : NetworkParams) : ℝ :=
  ∑' k : ℕ,
    if 2 ≤ k then
      diskPoissonPMF p.lam p.radius k *
        ∫ r₁ in (0 : ℝ)..p.radius,
          (r5Integral p k r₁ + r6Integral p k r₁) *
            paperNearestDistPDF p.lam p.radius r₁
    else 0

/-- Definitional equation for `paperJspLowerCaseC`. -/
lemma paperJspLowerCaseC_def (p : NetworkParams) :
    paperJspLowerCaseC p =
      ∑' k : ℕ,
        if 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ r₁ in (0 : ℝ)..p.radius,
              (r5Integral p k r₁ + r6Integral p k r₁) *
                paperNearestDistPDF p.lam p.radius r₁
        else 0 := rfl

/-- Appendices A–C Erlang shape discrepancy (`arXiv:2501.10743v1`, Appendices A–C, lines 511–750):
for $k \ge 2$ and $z > 0$ with $z \neq k - 1$, the Erlang$(k, 1)$ density
$\frac{z^{k - 1}}{(k - 1)!} e^{-z}$ written in Appendices A–C differs from the exact
Erlang$(k - 1, 1)$ density $\frac{z^{k - 2}}{(k - 2)!} e^{-z}$ of the $(k - 1)$-interferer sum
$Z = \sum_{n=2}^k g_n^j$ (`hasLaw_interfererSum_gammaMeasure`). -/
theorem erlangPDF_shape_k_ne_shape_sub_one {k : ℕ} (hk : 2 ≤ k) {z : ℝ} (hz : 0 < z)
    (hne : z ≠ ((k - 1 : ℕ) : ℝ)) :
    (z ^ (k - 1) / ((k - 1)! : ℝ)) * Real.exp (-z) ≠
      (z ^ (k - 2) / ((k - 2)! : ℝ)) * Real.exp (-z) := by
  intro heq
  have hexp : Real.exp (-z) ≠ 0 := (Real.exp_pos (-z)).ne'
  have hdiv := mul_right_cancel₀ hexp heq
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hfac : ((k - 1)! : ℝ) = ((k - 1 : ℕ) : ℝ) * ((k - 2)! : ℝ) := by
    conv_lhs => rw [hk1, Nat.factorial_succ, ← hk1]
    push_cast
    rfl
  have hpow : z ^ (k - 1) = z ^ (k - 2) * z := by
    conv_lhs => rw [hk1, pow_succ]
  have hzk2 : z ^ (k - 2) ≠ 0 := pow_ne_zero _ hz.ne'
  have hfk2 : ((k - 2)! : ℝ) ≠ 0 := by positivity
  have hkm1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < k - 1 := by omega
    positivity
  rw [hpow, hfac] at hdiv
  have hz_eq : z = ((k - 1 : ℕ) : ℝ) := by
    have h1 : z ^ (k - 2) * z / (((k - 1 : ℕ) : ℝ) * ((k - 2)! : ℝ)) =
        (z ^ (k - 2) / ((k - 2)! : ℝ)) * (z / ((k - 1 : ℕ) : ℝ)) := by ring
    rw [h1] at hdiv
    have h2 : z / ((k - 1 : ℕ) : ℝ) = 1 := by
      apply mul_left_cancel₀ (div_ne_zero hzk2 hfk2)
      rw [hdiv, mul_one]
    exact (div_eq_one_iff_eq hkm1).mp h2
  exact hne hz_eq

/-- For any $0 \le r_1 \le R$, integrating `farthestDistCondPDF lam R rK` over $r_K \in [r_1, R]$
yields $1 - F_{d_K \mid K \ge 2}(r_1)$. -/
theorem integral_rK_farthestDistCondPDF {lam R r₁ : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    (hr₁ : 0 ≤ r₁) (h1R : r₁ ≤ R) :
    ∫ rK in r₁..R, farthestDistCondPDF lam R rK = 1 - farthestDistCondCDF lam R r₁ := by
  let g : ℝ → ℝ := fun r ↦ (2 * lam * Real.pi * r *
    (Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) - Real.exp (-(lam * Real.pi * R ^ 2)))) /
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))
  have hcongr : Set.EqOn (farthestDistCondPDF lam R) g (Set.uIcc r₁ R) := by
    intro r hr
    rw [Set.uIcc_of_le h1R] at hr
    rw [farthestDistCondPDF_def, ite_eq_left ⟨hr₁.trans hr.1, hr.2⟩]
  have hcont : Continuous g := by dsimp [g]; fun_prop
  have hcdf_cont : Continuous (farthestDistCondCDF lam R) := by
    rw [funext (farthestDistCondCDF_def lam R)]
    fun_prop
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1R hcdf_cont.continuousOn
      (fun r _ ↦ hasDerivAt_farthestDistCondCDF lam R r) (hcont.intervalIntegrable r₁ R)]
  have hden : 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) ≠ 0 :=
    (probReal_diskCount_ge_two_pos hlam hR).ne'
  have hR1 : farthestDistCondCDF lam R R = 1 := by
    rw [farthestDistCondCDF_def]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, div_self hden]
  rw [hR1]

/-- For any $0 \le r_1 \le R$, `farthestDistCondCDF lam R r₁` equals
$\int_0^{r_1} f_{d_K \mid K \ge 2}(r)\,dr$ and is nonnegative. -/
theorem farthestDistCondCDF_eq_integral {lam R r₁ : ℝ}
    (hr₁ : 0 ≤ r₁) (h1R : r₁ ≤ R) :
    farthestDistCondCDF lam R r₁ = ∫ r in (0 : ℝ)..r₁, farthestDistCondPDF lam R r := by
  let g : ℝ → ℝ := fun r ↦ (2 * lam * Real.pi * r *
    (Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) - Real.exp (-(lam * Real.pi * R ^ 2)))) /
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))
  have hcongr : Set.EqOn (farthestDistCondPDF lam R) g (Set.uIcc 0 r₁) := by
    intro r hr
    rw [Set.uIcc_of_le hr₁] at hr
    rw [farthestDistCondPDF_def, ite_eq_left ⟨hr.1, hr.2.trans h1R⟩]
  have hcont : Continuous g := by dsimp [g]; fun_prop
  have hcdf_cont : Continuous (farthestDistCondCDF lam R) := by
    rw [funext (farthestDistCondCDF_def lam R)]
    fun_prop
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr₁ hcdf_cont.continuousOn
      (fun r _ ↦ hasDerivAt_farthestDistCondCDF lam R r) (hcont.intervalIntegrable 0 r₁)]
  have h0 : farthestDistCondCDF lam R 0 = 0 := by
    rw [farthestDistCondCDF_def]
    simp only [zero_pow two_ne_zero, sub_zero, mul_zero, add_zero, one_mul, sub_self, zero_div]
  rw [h0, sub_zero]

/-- Product-of-marginals discrepancy on the order-statistic triangle $0 \le r_1 \le r_K \le R$
(`arXiv:2501.10743v1`, Theorems 1–2, `\eqref{theorem1eq}` and `\eqref{theoremUeq}`):
integrating the product of the marginal densities
$f_{d_1 \mid K \ge 2}(r_1) f_{d_K \mid K \ge 2}(r_K)$
over $0 \le r_1 \le r_K \le R$ yields a value strictly less than $1$, whereas the exact
conditional joint order-statistic density `jointOrderStatCondPDF R k` integrates to $1$ on
$0 \le r_1 \le r_K \le R$ (`integral_jointOrderStatCondPDF_one`). -/
theorem integral_triangle_prod_nearest_farthestCondPDF_lt_one {lam R : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) :
    (∫ r₁ in (0 : ℝ)..R, ∫ rK in r₁..R,
      nearestDistCondPDF lam R r₁ * farthestDistCondPDF lam R rK) < 1 := by
  have hpi := Real.pi_pos
  have hden : 0 < 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) :=
    probReal_diskCount_ge_two_pos hlam hR
  let g₁ : ℝ → ℝ := fun r ↦ (2 * lam * Real.pi * r *
    (Real.exp (-(lam * Real.pi * r ^ 2)) - Real.exp (-(lam * Real.pi * R ^ 2)))) /
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))
  let gK : ℝ → ℝ := fun r ↦ (2 * lam * Real.pi * r *
    (Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) - Real.exp (-(lam * Real.pi * R ^ 2)))) /
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))
  have hg₁_cont : Continuous g₁ := by dsimp [g₁]; fun_prop
  have hgK_cont : Continuous gK := by dsimp [gK]; fun_prop
  have hcdf_cont : Continuous (farthestDistCondCDF lam R) := by
    rw [funext (farthestDistCondCDF_def lam R)]
    fun_prop
  have hcongr_lhs : Set.EqOn
      (fun r₁ ↦ ∫ rK in r₁..R, nearestDistCondPDF lam R r₁ * farthestDistCondPDF lam R rK)
      (fun r₁ ↦ g₁ r₁ * (1 - farthestDistCondCDF lam R r₁)) (Set.uIcc 0 R) := by
    intro r₁ hr₁
    rw [Set.uIcc_of_le hR.le] at hr₁
    dsimp only
    rw [intervalIntegral.integral_const_mul,
      integral_rK_farthestDistCondPDF hlam hR hr₁.1 hr₁.2,
      nearestDistCondPDF_def, ite_eq_left ⟨hr₁.1, hr₁.2⟩]
  have hcongr_rhs : Set.EqOn (nearestDistCondPDF lam R) g₁ (Set.uIcc 0 R) := by
    intro r₁ hr₁
    rw [Set.uIcc_of_le hR.le] at hr₁
    rw [nearestDistCondPDF_def, ite_eq_left ⟨hr₁.1, hr₁.2⟩]
  rw [intervalIntegral.integral_congr hcongr_lhs]
  conv_rhs =>
    rw [← integral_nearestDistCondPDF hlam hR,
      intervalIntegral.integral_congr hcongr_rhs]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hR
    (hg₁_cont.mul (continuous_const.sub hcdf_cont)).continuousOn hg₁_cont.continuousOn ?_ ?_
  · intro r₁ hr₁
    have hr₁_Icc : 0 ≤ r₁ ∧ r₁ ≤ R := ⟨hr₁.1.le, hr₁.2⟩
    have hg₁_nonneg : 0 ≤ g₁ r₁ := by
      have h := nearestDistCondPDF_nonneg hlam hR r₁
      rwa [nearestDistCondPDF_def, ite_eq_left hr₁_Icc] at h
    have hcdf_nonneg : 0 ≤ farthestDistCondCDF lam R r₁ := by
      rw [farthestDistCondCDF_eq_integral hr₁.1.le hr₁.2]
      exact intervalIntegral.integral_nonneg hr₁.1.le fun r _ ↦
        farthestDistCondPDF_nonneg hlam hR r
    exact mul_le_of_le_one_right hg₁_nonneg (by linarith)
  · refine ⟨R / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hR2_pos : 0 < R / 2 := half_pos hR
    have hR2_lt : (R / 2) ^ 2 < R ^ 2 := by nlinarith
    have hlam_pi : 0 < lam * Real.pi := mul_pos hlam hpi
    have hmul_lt : lam * Real.pi * (R / 2) ^ 2 < lam * Real.pi * R ^ 2 :=
      mul_lt_mul_of_pos_left hR2_lt hlam_pi
    have hmul_pos : 0 < lam * Real.pi * (R / 2) ^ 2 := by positivity
    have hg₁_pos : 0 < g₁ (R / 2) := by
      dsimp [g₁]
      refine div_pos (mul_pos (by positivity) (sub_pos.mpr ?_)) hden
      exact Real.exp_lt_exp.mpr (by linarith)
    have hgK_pos : 0 < gK (R / 2) := by
      dsimp [gK]
      refine div_pos (mul_pos (by positivity) (sub_pos.mpr ?_)) hden
      exact Real.exp_lt_exp.mpr (by linarith)
    have hcdf_pos : 0 < farthestDistCondCDF lam R (R / 2) := by
      rw [farthestDistCondCDF_eq_integral hR2_pos.le (by linarith)]
      have hcongr_half : Set.EqOn (farthestDistCondPDF lam R) gK (Set.uIcc 0 (R / 2)) := by
        intro r hr
        rw [Set.uIcc_of_le hR2_pos.le] at hr
        rw [farthestDistCondPDF_def, ite_eq_left ⟨hr.1, hr.2.trans (by linarith)⟩]
      rw [intervalIntegral.integral_congr hcongr_half]
      conv_lhs => rw [← intervalIntegral.integral_zero (μ := volume) (a := 0) (b := R / 2)]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hR2_pos
        continuousOn_const hgK_cont.continuousOn (fun r hr ↦ ?_)
        ⟨R / 2, ⟨hR2_pos.le, le_rfl⟩, hgK_pos⟩
      have h := farthestDistCondPDF_nonneg hlam hR r
      rw [farthestDistCondPDF_def, ite_eq_left ⟨hr.1.le, hr.2.trans (by linarith)⟩] at h
      exact h
    nlinarith

/-- Repaired Theorem 1 lower bound $\mu_{\phi,L}$ (Case B, `\eqref{theorem1eq}`): Poisson mixture
over $k \ge 2$ of the conditional order-statistic triangle integral of $R_1 + R_2$ with Erlang
shape $m = k - 1$ for the $k - 1$ interferers and conditional joint density
$f_{d_1, d_K \mid K=k}(r_1, r_K)$ on $0 \le r_1 \le r_K \le R$. -/
def repairedJspLowerCaseB (p : NetworkParams) : ℝ :=
  ∑' k : ℕ,
    if 2 ≤ k then
      diskPoissonPMF p.lam p.radius k *
        ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
          (r1Integral p (k - 1) r₁ rK + r2Integral p (k - 1) r₁ rK) *
            jointOrderStatCondPDF p.radius k r₁ rK
    else 0

/-- Definitional equation for `repairedJspLowerCaseB`. -/
lemma repairedJspLowerCaseB_def (p : NetworkParams) :
    repairedJspLowerCaseB p =
      ∑' k : ℕ,
        if 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
              (r1Integral p (k - 1) r₁ rK + r2Integral p (k - 1) r₁ rK) *
                jointOrderStatCondPDF p.radius k r₁ rK
        else 0 := rfl

/-- Repaired Theorem 2 upper bound $\mu_{\phi,U}$ (`\eqref{theoremUeq}`): Poisson mixture over
$k \ge 2$ of the conditional order-statistic triangle integral of $R_3 + R_4$ with Erlang shape
$m = k - 1$ and conditional joint density $f_{d_1, d_K \mid K=k}(r_1, r_K)$ on
$0 \le r_1 \le r_K \le R$. -/
def repairedJspUpper (p : NetworkParams) : ℝ :=
  ∑' k : ℕ,
    if 2 ≤ k then
      diskPoissonPMF p.lam p.radius k *
        ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
          (r3Integral p (k - 1) r₁ rK + r4Integral p (k - 1) r₁ rK) *
            jointOrderStatCondPDF p.radius k r₁ rK
    else 0

/-- Definitional equation for `repairedJspUpper`. -/
lemma repairedJspUpper_def (p : NetworkParams) :
    repairedJspUpper p =
      ∑' k : ℕ,
        if 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
              (r3Integral p (k - 1) r₁ rK + r4Integral p (k - 1) r₁ rK) *
                jointOrderStatCondPDF p.radius k r₁ rK
        else 0 := rfl

/-- Repaired Theorem 3 lower bound $\mu_{\phi,L}$ (Case C, `\eqref{theorem1eqC}`): Poisson mixture
over $k \ge 2$ of the conditional marginal order-statistic integral of $R_5 + R_6$ with Erlang
shape $m = k - 1$ and conditional nearest-distance density $f_{d_1 \mid K=k}(r_1)$ on
$0 \le r_1 \le R$. -/
def repairedJspLowerCaseC (p : NetworkParams) : ℝ :=
  ∑' k : ℕ,
    if 2 ≤ k then
      diskPoissonPMF p.lam p.radius k *
        ∫ r₁ in (0 : ℝ)..p.radius,
          (r5Integral p (k - 1) r₁ + r6Integral p (k - 1) r₁) *
            nearestDistCondGivenCountPDF p.radius k r₁
    else 0

/-- Definitional equation for `repairedJspLowerCaseC`. -/
lemma repairedJspLowerCaseC_def (p : NetworkParams) :
    repairedJspLowerCaseC p =
      ∑' k : ℕ,
        if 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ r₁ in (0 : ℝ)..p.radius,
              (r5Integral p (k - 1) r₁ + r6Integral p (k - 1) r₁) *
                nearestDistCondGivenCountPDF p.radius k r₁
        else 0 := rfl

/-- The repaired Theorem 1 series `repairedJspLowerCaseB` equals the Poisson($\lambda \pi R^2$)
mixture over $k \ge 2$ of the spatial-fading expectations under `diskSampleMeasure`. -/
theorem repairedJspLowerCaseB_eq_tsum_diskSampleMeasure {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    repairedJspLowerCaseB p =
      ∑' k : ℕ,
        if h : 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ z, condFadingProbLower p (k - 1)
              (nearestOfVec s₁ (by omega) z) (farthestOfVec s₁ (by omega) z)
              ∂diskSampleMeasure s₁ p.radius k
        else 0 := by
  rw [repairedJspLowerCaseB_def]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : 2 ≤ k
  · rw [dite_eq_left hk, ite_eq_left hk, integral_diskSampleMeasure_condFadingProbLower hp hk s₁]
  · rw [dite_eq_right hk, ite_eq_right hk]

/-- The repaired Theorem 2 series `repairedJspUpper` equals the Poisson($\lambda \pi R^2$)
mixture over $k \ge 2$ of the spatial-fading expectations under `diskSampleMeasure`. -/
theorem repairedJspUpper_eq_tsum_diskSampleMeasure {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    repairedJspUpper p =
      ∑' k : ℕ,
        if h : 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ z, condFadingProbUpper p (k - 1)
              (nearestOfVec s₁ (by omega) z) (farthestOfVec s₁ (by omega) z)
              ∂diskSampleMeasure s₁ p.radius k
        else 0 := by
  rw [repairedJspUpper_def]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : 2 ≤ k
  · rw [dite_eq_left hk, ite_eq_left hk,
      integral_diskSampleMeasure_condFadingProbUpper hp hk s₁]
  · rw [dite_eq_right hk, ite_eq_right hk]

/-- The repaired Theorem 3 series `repairedJspLowerCaseC` equals the Poisson($\lambda \pi R^2$)
mixture over $k \ge 2$ of the spatial-fading expectations under `diskSampleMeasure`. -/
theorem repairedJspLowerCaseC_eq_tsum_diskSampleMeasure {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    repairedJspLowerCaseC p =
      ∑' k : ℕ,
        if h : 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ z, condFadingProbCaseC p (k - 1) (nearestOfVec s₁ (by omega) z)
              ∂diskSampleMeasure s₁ p.radius k
        else 0 := by
  rw [repairedJspLowerCaseC_def]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : 2 ≤ k
  · rw [dite_eq_left hk, ite_eq_left hk,
      integral_diskSampleMeasure_condFadingProbCaseC hp hk s₁]
  · rw [dite_eq_right hk, ite_eq_right hk]

/-! ### Conditional Given-$K=k$ Ordering and Global Sandwich Inequality -/

/-- For every transmitter count $k \ge 2$, the conditional given-$K=k$ spatial-fading expectations
satisfy $0 \le \text{Case B} \le \text{Case C} \le \text{Upper} \le 1$. -/
theorem givenCount_jsp_bounds_and_ordering {p : NetworkParams} (hp : p.IsPositive)
    {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
          (r1Integral p (k - 1) r₁ rK + r2Integral p (k - 1) r₁ rK) *
            jointOrderStatCondPDF p.radius k r₁ rK) ∧
      (∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
          (r1Integral p (k - 1) r₁ rK + r2Integral p (k - 1) r₁ rK) *
            jointOrderStatCondPDF p.radius k r₁ rK) ≤
        (∫ r₁ in (0 : ℝ)..p.radius,
          (r5Integral p (k - 1) r₁ + r6Integral p (k - 1) r₁) *
            nearestDistCondGivenCountPDF p.radius k r₁) ∧
      (∫ r₁ in (0 : ℝ)..p.radius,
          (r5Integral p (k - 1) r₁ + r6Integral p (k - 1) r₁) *
            nearestDistCondGivenCountPDF p.radius k r₁) ≤
        (∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
          (r3Integral p (k - 1) r₁ rK + r4Integral p (k - 1) r₁ rK) *
            jointOrderStatCondPDF p.radius k r₁ rK) ∧
      (∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
          (r3Integral p (k - 1) r₁ rK + r4Integral p (k - 1) r₁ rK) *
            jointOrderStatCondPDF p.radius k r₁ rK) ≤ 1 := by
  have hR : 0 < p.radius := hp.2.1
  have hm : 1 ≤ k - 1 := by omega
  let _ : IsProbabilityMeasure (diskSampleMeasure (0 : EuclideanSpace ℝ (Fin 2)) p.radius k) :=
    isProbabilityMeasure_diskSampleMeasure hR 0 k
  rw [← integral_diskSampleMeasure_condFadingProbLower hp hk 0,
    ← integral_diskSampleMeasure_condFadingProbCaseC hp hk 0,
    ← integral_diskSampleMeasure_condFadingProbUpper hp hk 0]
  have hintL := integrable_diskSampleMeasure_of_uncurry hR hk 0
    (measurable_uncurry_condFadingProbLower p hm)
    (fun x y ↦ ⟨(condFadingProb_bounds p hm x y).1, (condFadingProb_bounds p hm x y).2.1⟩)
  have hintC := integrable_diskSampleMeasure_of_nearest hR hk 0
    (measurable_condFadingProbCaseC p hm)
    (fun x ↦ ⟨(condFadingProb_bounds p hm x x).2.2.2.2.1,
      (condFadingProb_bounds p hm x x).2.2.2.2.2⟩)
  have hintU := integrable_diskSampleMeasure_of_uncurry hR hk 0
    (measurable_uncurry_condFadingProbUpper p hm)
    (fun x y ↦ ⟨(condFadingProb_bounds p hm x y).2.2.1, (condFadingProb_bounds p hm x y).2.2.2.1⟩)
  have hae_pos := ae_nearest_pos_and_le_farthest hR hk 0
  refine ⟨integral_nonneg fun z ↦ (condFadingProb_bounds p hm _ _).1, ?_, ?_, ?_⟩
  · refine integral_mono_ae hintL hintC ?_
    filter_upwards [hae_pos] with z ⟨hd₁, h1K⟩
    have hdK : 0 < farthestOfVec 0 (by omega) z := hd₁.trans_le h1K
    rw [condFadingProbLower_def, condFadingProbCaseC_def,
      fadingProbLower_eq_r1_add_r2 hp hm hd₁ hdK,
      fadingProbCaseC_eq_r5_add_r6 hp hm hd₁]
    exact (r1_add_r2_le_r5_add_r6_le_r3_add_r4 hp hm hd₁ h1K).2.1
  · refine integral_mono_ae hintC hintU ?_
    filter_upwards [hae_pos] with z ⟨hd₁, h1K⟩
    have hdK : 0 < farthestOfVec 0 (by omega) z := hd₁.trans_le h1K
    rw [condFadingProbCaseC_def, condFadingProbUpper_def,
      fadingProbCaseC_eq_r5_add_r6 hp hm hd₁,
      fadingProbUpper_eq_r3_add_r4 hp hm hd₁ hdK]
    exact (r1_add_r2_le_r5_add_r6_le_r3_add_r4 hp hm hd₁ h1K).2.2.1
  · calc ∫ z, condFadingProbUpper p (k - 1)
          (nearestOfVec 0 (by omega) z) (farthestOfVec 0 (by omega) z)
          ∂diskSampleMeasure 0 p.radius k
        ≤ ∫ _, (1 : ℝ) ∂diskSampleMeasure 0 p.radius k :=
          integral_mono hintU (integrable_const 1)
            (fun z ↦ (condFadingProb_bounds p hm _ _).2.2.2.1)
      _ = 1 := by simp

/-- Summability of the series terms in `repairedJspLowerCaseB`. -/
theorem summable_repairedJspLowerCaseB_term {p : NetworkParams} (hp : p.IsPositive) :
    Summable (fun k : ℕ ↦
      if 2 ≤ k then
        diskPoissonPMF p.lam p.radius k *
          ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
            (r1Integral p (k - 1) r₁ rK + r2Integral p (k - 1) r₁ rK) *
              jointOrderStatCondPDF p.radius k r₁ rK
      else 0) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (summable_diskPoissonPMF_ge_two hp.1.le p.radius)
  · split_ifs with hk
    · exact mul_nonneg (diskPoissonPMF_nonneg hp.1.le p.radius k)
        (givenCount_jsp_bounds_and_ordering hp hk).1
    · exact le_rfl
  · split_ifs with hk
    · have hb := givenCount_jsp_bounds_and_ordering hp hk
      exact mul_le_of_le_one_right (diskPoissonPMF_nonneg hp.1.le p.radius k)
        (hb.2.1.trans (hb.2.2.1.trans hb.2.2.2))
    · exact le_rfl

/-- Summability of the series terms in `repairedJspLowerCaseC`. -/
theorem summable_repairedJspLowerCaseC_term {p : NetworkParams} (hp : p.IsPositive) :
    Summable (fun k : ℕ ↦
      if 2 ≤ k then
        diskPoissonPMF p.lam p.radius k *
          ∫ r₁ in (0 : ℝ)..p.radius,
            (r5Integral p (k - 1) r₁ + r6Integral p (k - 1) r₁) *
              nearestDistCondGivenCountPDF p.radius k r₁
      else 0) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (summable_diskPoissonPMF_ge_two hp.1.le p.radius)
  · by_cases hk : 2 ≤ k <;> [rw [ite_eq_left hk]; rw [ite_eq_right hk]]
    have hb := givenCount_jsp_bounds_and_ordering hp hk
    exact mul_nonneg (diskPoissonPMF_nonneg hp.1.le p.radius k) (hb.1.trans hb.2.1)
  · by_cases hk : 2 ≤ k <;> [skip; rw [ite_eq_right hk, ite_eq_right hk]]
    rw [ite_eq_left hk, ite_eq_left hk]
    have hb := givenCount_jsp_bounds_and_ordering hp hk
    exact mul_le_of_le_one_right (diskPoissonPMF_nonneg hp.1.le p.radius k)
      (hb.2.2.1.trans hb.2.2.2)

/-- Summability of the series terms in `repairedJspUpper`. -/
theorem summable_repairedJspUpper_term {p : NetworkParams} (hp : p.IsPositive) :
    Summable (fun k : ℕ ↦
      if 2 ≤ k then
        diskPoissonPMF p.lam p.radius k *
          ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
            (r3Integral p (k - 1) r₁ rK + r4Integral p (k - 1) r₁ rK) *
              jointOrderStatCondPDF p.radius k r₁ rK
      else 0) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (summable_diskPoissonPMF_ge_two hp.1.le p.radius)
  · split_ifs with hk
    · have hb := givenCount_jsp_bounds_and_ordering hp hk
      exact mul_nonneg (diskPoissonPMF_nonneg hp.1.le p.radius k)
        (hb.1.trans (hb.2.1.trans hb.2.2.1))
    · exact le_rfl
  · split_ifs with hk
    · have hb := givenCount_jsp_bounds_and_ordering hp hk
      exact mul_le_of_le_one_right (diskPoissonPMF_nonneg hp.1.le p.radius k) hb.2.2.2
    · exact le_rfl

/-- Global probability sandwich and ordering of the repaired Joint Success Probability bounds
(Theorems 1, 2, and 3):
$0 \le \mu_{\phi,L}^{\mathrm{Case\,B}} \le \mu_{\phi,L}^{\mathrm{Case\,C}} \le \mu_{\phi,U}
\le 1 - (1 + \lambda \pi R^2) e^{-\lambda \pi R^2} \le 1$. -/
theorem repairedJsp_sandwich {p : NetworkParams} (hp : p.IsPositive) :
    0 ≤ repairedJspLowerCaseB p ∧
      repairedJspLowerCaseB p ≤ repairedJspLowerCaseC p ∧
      repairedJspLowerCaseC p ≤ repairedJspUpper p ∧
      repairedJspUpper p ≤
        1 - (1 + p.lam * Real.pi * p.radius ^ 2) *
          Real.exp (-(p.lam * Real.pi * p.radius ^ 2)) ∧
      1 - (1 + p.lam * Real.pi * p.radius ^ 2) *
        Real.exp (-(p.lam * Real.pi * p.radius ^ 2)) ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [repairedJspLowerCaseB_def]
    refine tsum_nonneg fun k ↦ ?_
    split_ifs with hk
    · exact mul_nonneg (diskPoissonPMF_nonneg hp.1.le p.radius k)
        (givenCount_jsp_bounds_and_ordering hp hk).1
    · exact le_rfl
  · rw [repairedJspLowerCaseB_def, repairedJspLowerCaseC_def]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (summable_repairedJspLowerCaseB_term hp) (summable_repairedJspLowerCaseC_term hp)
    by_cases hk : 2 ≤ k <;> [skip; rw [ite_eq_right hk, ite_eq_right hk]]
    rw [ite_eq_left hk, ite_eq_left hk]
    exact mul_le_mul_of_nonneg_left (givenCount_jsp_bounds_and_ordering hp hk).2.1
      (diskPoissonPMF_nonneg hp.1.le p.radius k)
  · rw [repairedJspLowerCaseC_def, repairedJspUpper_def]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (summable_repairedJspLowerCaseC_term hp) (summable_repairedJspUpper_term hp)
    by_cases hk : 2 ≤ k <;> [skip; rw [ite_eq_right hk, ite_eq_right hk]]
    rw [ite_eq_left hk, ite_eq_left hk]
    exact mul_le_mul_of_nonneg_left (givenCount_jsp_bounds_and_ordering hp hk).2.2.1
      (diskPoissonPMF_nonneg hp.1.le p.radius k)
  · rw [repairedJspUpper_def,
      ← (hasSum_diskPoissonPMF_ge_two (lam := p.lam) (R := p.radius)).tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (summable_repairedJspUpper_term hp) (summable_diskPoissonPMF_ge_two hp.1.le p.radius)
    split_ifs with hk
    · exact mul_le_of_le_one_right (diskPoissonPMF_nonneg hp.1.le p.radius k)
        (givenCount_jsp_bounds_and_ordering hp hk).2.2.2
    · exact le_rfl
  · have hlam : 0 < p.lam := hp.1
    have hR : 0 < p.radius := hp.2.1
    have hpos : 0 ≤ (1 + p.lam * Real.pi * p.radius ^ 2) *
        Real.exp (-(p.lam * Real.pi * p.radius ^ 2)) := by positivity
    linarith

/-! ### Section V: Transmit-Power ($P_t$) Invariance of SIR and Monotonicity of JSP Bounds -/

/-- Updating `txPower` leaves the SIR threshold $\beta = 2^{\sigma / ((1 - \xi)\tau B)} - 1$
unchanged. -/
@[simp]
theorem sirThreshold_withTxPower (p : NetworkParams) (Pt : ℝ) :
    sirThreshold (p.withTxPower Pt) = sirThreshold p := rfl

/-- Section V SIR invariance: in the interference-limited regime, scaling the common transmit power
$P_t > 0$ of all active transmitters leaves the exact SIR (`\eqref{eq2}`) invariant. -/
theorem sir_withTxPower_eq {p : NetworkParams} (hp : p.IsPositive)
    {Pt : ℝ} (hPt : 0 < Pt) (s : FadingDiskState) (hk : 0 < s.count) :
    sir (p.withTxPower Pt) s hk = sir p s hk := by
  have hpPt : 0 < p.txPower := hp.2.2.2.1
  rw [sir_def, sir_def, signalPower_def, signalPower_def,
    interferencePower_def, interferencePower_def]
  change (Pt * s.fadingGains (nearestIdx s hk) * (nearestDist s hk) ^ (-p.pathLoss)) /
      (Pt * ∑ i ∈ Finset.univ.erase (nearestIdx s hk),
        s.fadingGains i * (txDist s i) ^ (-p.pathLoss)) =
    (p.txPower * s.fadingGains (nearestIdx s hk) * (nearestDist s hk) ^ (-p.pathLoss)) /
      (p.txPower * ∑ i ∈ Finset.univ.erase (nearestIdx s hk),
        s.fadingGains i * (txDist s i) ^ (-p.pathLoss))
  rw [mul_assoc Pt, mul_assoc p.txPower,
    mul_div_mul_left _ _ hPt.ne', mul_div_mul_left _ _ hpPt.ne']

/-- Section V SIR lower-bound invariance: scaling the common transmit power $P_t > 0$ leaves the
SIR lower bound $\Upsilon_1^{j,\min}$ (`\eqref{SII_min}`) invariant. -/
theorem minSir_withTxPower_eq {p : NetworkParams} (hp : p.IsPositive)
    {Pt : ℝ} (hPt : 0 < Pt) {s : FadingDiskState} (hs : s.InDisk p.radius)
    (hk : 0 < s.count) :
    minSir (p.withTxPower Pt) s hk = minSir p s hk := by
  rw [minSir_eq_div (hp.withTxPower hPt) hs hk, minSir_eq_div hp hs hk]

/-- Section V SIR upper-bound invariance: scaling the common transmit power $P_t > 0$ leaves the
SIR upper bound $\Upsilon_1^{j,\max}$ (`\eqref{SII_max}`) invariant. -/
theorem maxSir_withTxPower_eq {p : NetworkParams} (hp : p.IsPositive)
    {Pt : ℝ} (hPt : 0 < Pt) (s : FadingDiskState) (hk : 0 < s.count) :
    maxSir (p.withTxPower Pt) s hk = maxSir p s hk := by
  rw [maxSir_eq_div (hp.withTxPower hPt) s hk, maxSir_eq_div hp s hk]
  rfl

/-- Pathwise monotonicity of `linearHarvestedEnergy` with respect to transmit power $P_t$. -/
theorem linearHarvestedEnergy_withTxPower_mono {p : NetworkParams} (hp : p.IsPositive)
    {Pt₁ Pt₂ : ℝ} (h12 : Pt₁ ≤ Pt₂) (s : FadingDiskState) (hk : 0 < s.count)
    (hfad : ∀ i, 0 ≤ s.fadingGains i) (hd : ∀ i, 0 < txDist s i) :
    linearHarvestedEnergy (p.withTxPower Pt₁) s hk ≤
      linearHarvestedEnergy (p.withTxPower Pt₂) s hk := by
  rcases hp with ⟨_, _, _, _, hη, _, hτ, hξ, _, _, _, _⟩
  rw [linearHarvestedEnergy_def, linearHarvestedEnergy_def,
    totalReceivedPower_def, totalReceivedPower_def,
    signalPower_def, signalPower_def,
    interferencePower_def, interferencePower_def]
  change p.efficiency * p.slotFraction * p.slotDuration *
      (Pt₁ * s.fadingGains (nearestIdx s hk) * (nearestDist s hk) ^ (-p.pathLoss) +
        Pt₁ * ∑ i ∈ Finset.univ.erase (nearestIdx s hk),
          s.fadingGains i * (txDist s i) ^ (-p.pathLoss)) ≤
    p.efficiency * p.slotFraction * p.slotDuration *
      (Pt₂ * s.fadingGains (nearestIdx s hk) * (nearestDist s hk) ^ (-p.pathLoss) +
        Pt₂ * ∑ i ∈ Finset.univ.erase (nearestIdx s hk),
          s.fadingGains i * (txDist s i) ^ (-p.pathLoss))
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · have hpos : 0 ≤ s.fadingGains (nearestIdx s hk) * (nearestDist s hk) ^ (-p.pathLoss) :=
      mul_nonneg (hfad _) (Real.rpow_nonneg (hd _).le _)
    nlinarith
  · refine mul_le_mul_of_nonneg_right h12 ?_
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (hfad i) (Real.rpow_nonneg (hd i).le _)

/-- Monotonicity of `minHarvestedEnergyRadial` with respect to transmit power $P_t$ for
nonnegative distances and fading gains. -/
theorem minHarvestedEnergyRadial_withTxPower_mono {p : NetworkParams} (hp : p.IsPositive)
    {Pt₁ Pt₂ : ℝ} (h12 : Pt₁ ≤ Pt₂) {d₁ dK g₁ z : ℝ}
    (hd₁ : 0 < d₁) (hdK : 0 < dK) (hg₁ : 0 ≤ g₁) (hz : 0 ≤ z) :
    minHarvestedEnergyRadial (p.withTxPower Pt₁) d₁ dK g₁ z ≤
      minHarvestedEnergyRadial (p.withTxPower Pt₂) d₁ dK g₁ z := by
  rcases hp with ⟨_, _, _, _, hη, _, hτ, hξ, _, _, _, _⟩
  rw [minHarvestedEnergyRadial_def, minHarvestedEnergyRadial_def]
  change p.efficiency * p.slotFraction * p.slotDuration * Pt₁ *
      (g₁ * d₁ ^ (-p.pathLoss) + dK ^ (-p.pathLoss) * z) ≤
    p.efficiency * p.slotFraction * p.slotDuration * Pt₂ *
      (g₁ * d₁ ^ (-p.pathLoss) + dK ^ (-p.pathLoss) * z)
  have hsum : 0 ≤ g₁ * d₁ ^ (-p.pathLoss) + dK ^ (-p.pathLoss) * z :=
    add_nonneg (mul_nonneg hg₁ (Real.rpow_pos_of_pos hd₁ _).le)
      (mul_nonneg (Real.rpow_pos_of_pos hdK _).le hz)
  refine mul_le_mul_of_nonneg_right ?_ hsum
  exact mul_le_mul_of_nonneg_left h12 (by positivity)

/-- Monotonicity of `maxHarvestedEnergyRadial` with respect to transmit power $P_t$ for
nonnegative distances and fading gains. -/
theorem maxHarvestedEnergyRadial_withTxPower_mono {p : NetworkParams} (hp : p.IsPositive)
    {Pt₁ Pt₂ : ℝ} (h12 : Pt₁ ≤ Pt₂) {d₁ g₁ z : ℝ}
    (hd₁ : 0 < d₁) (hg₁ : 0 ≤ g₁) (hz : 0 ≤ z) :
    maxHarvestedEnergyRadial (p.withTxPower Pt₁) d₁ g₁ z ≤
      maxHarvestedEnergyRadial (p.withTxPower Pt₂) d₁ g₁ z := by
  rcases hp with ⟨_, _, _, _, hη, _, hτ, hξ, _, _, _, _⟩
  rw [maxHarvestedEnergyRadial_def, maxHarvestedEnergyRadial_def]
  change p.efficiency * p.slotFraction * p.slotDuration * Pt₁ *
      (g₁ * d₁ ^ (-p.pathLoss) + d₁ ^ (-p.pathLoss) * z) ≤
    p.efficiency * p.slotFraction * p.slotDuration * Pt₂ *
      (g₁ * d₁ ^ (-p.pathLoss) + d₁ ^ (-p.pathLoss) * z)
  have hsum : 0 ≤ g₁ * d₁ ^ (-p.pathLoss) + d₁ ^ (-p.pathLoss) * z :=
    add_nonneg (mul_nonneg hg₁ (Real.rpow_pos_of_pos hd₁ _).le)
      (mul_nonneg (Real.rpow_pos_of_pos hd₁ _).le hz)
  refine mul_le_mul_of_nonneg_right ?_ hsum
  exact mul_le_mul_of_nonneg_left h12 (by positivity)

/-- Section V monotonicity of the exact Joint Success Probability `jointSuccessProb` with respect
to transmit power $0 < P_{t,1} \le P_{t,2}$: increasing $P_t$ increases harvested energy while
leaving SIR invariant. -/
theorem jointSuccessProb_withTxPower_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams} (hp : p.IsPositive)
    {Pt₁ Pt₂ : ℝ} (hPt₁ : 0 < Pt₁) (h12 : Pt₁ ≤ Pt₂)
    (hdisk : ∀ ω, (state ω).InDisk p.radius) :
    jointSuccessProb P state (p.withTxPower Pt₁) ≤
      jointSuccessProb P state (p.withTxPower Pt₂) := by
  have hPt₂ : 0 < Pt₂ := hPt₁.trans_le h12
  rw [jointSuccessProb_def, jointSuccessProb_def]
  refine measureReal_mono fun ω ⟨h2, hE, hS⟩ ↦ ⟨h2, ?_, ?_⟩
  · exact hE.trans_le (linearHarvestedEnergy_withTxPower_mono hp h12 (state ω) (by omega)
      (fun i ↦ ((hdisk ω).2 i).le) (fun i ↦ ((hdisk ω).1 i).1))
  · rwa [sirThreshold_withTxPower, sir_withTxPower_eq hp hPt₂,
      ← sirThreshold_withTxPower p Pt₁, ← sir_withTxPower_eq hp hPt₁]

/-- Monotonicity of `condFadingProbLower` with respect to transmit power
$0 < P_{t,1} \le P_{t,2}$. -/
theorem condFadingProbLower_withTxPower_mono {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {Pt₁ Pt₂ : ℝ} (h12 : Pt₁ ≤ Pt₂)
    {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) :
    condFadingProbLower (p.withTxPower Pt₁) m d₁ dK ≤
      condFadingProbLower (p.withTxPower Pt₂) m d₁ dK := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  rw [condFadingProbLower_def, condFadingProbLower_def, Measure.real_def, Measure.real_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
    with q hq ⟨hE, hS⟩
  exact ⟨hE.trans_le
    (minHarvestedEnergyRadial_withTxPower_mono hp h12 hd₁ hdK hq.1.le hq.2.le), hS⟩

/-- Monotonicity of `condFadingProbUpper` with respect to transmit power
$0 < P_{t,1} \le P_{t,2}$. -/
theorem condFadingProbUpper_withTxPower_mono {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {Pt₁ Pt₂ : ℝ} (h12 : Pt₁ ≤ Pt₂)
    {d₁ dK : ℝ} (hd₁ : 0 < d₁) :
    condFadingProbUpper (p.withTxPower Pt₁) m d₁ dK ≤
      condFadingProbUpper (p.withTxPower Pt₂) m d₁ dK := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  rw [condFadingProbUpper_def, condFadingProbUpper_def, Measure.real_def, Measure.real_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
    with q hq ⟨hE, hS⟩
  exact ⟨hE.trans_le
    (maxHarvestedEnergyRadial_withTxPower_mono hp h12 hd₁ hq.1.le hq.2.le), hS⟩

/-- Monotonicity of `condFadingProbCaseC` with respect to transmit power
$0 < P_{t,1} \le P_{t,2}$. -/
theorem condFadingProbCaseC_withTxPower_mono {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {Pt₁ Pt₂ : ℝ} (h12 : Pt₁ ≤ Pt₂)
    {d₁ : ℝ} (hd₁ : 0 < d₁) :
    condFadingProbCaseC (p.withTxPower Pt₁) m d₁ ≤
      condFadingProbCaseC (p.withTxPower Pt₂) m d₁ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  rw [condFadingProbCaseC_def, condFadingProbCaseC_def, Measure.real_def, Measure.real_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
    with q hq ⟨hE, hS⟩
  exact ⟨hE.trans_le
    (maxHarvestedEnergyRadial_withTxPower_mono hp h12 hd₁ hq.1.le hq.2.le), hS⟩

/-- Section V monotonicity of the repaired Theorem 1 lower bound `repairedJspLowerCaseB` with
respect to transmit power $0 < P_{t,1} \le P_{t,2}$. -/
theorem repairedJspLowerCaseB_withTxPower_mono {p : NetworkParams} (hp : p.IsPositive)
    {Pt₁ Pt₂ : ℝ} (hPt₁ : 0 < Pt₁) (h12 : Pt₁ ≤ Pt₂) :
    repairedJspLowerCaseB (p.withTxPower Pt₁) ≤
      repairedJspLowerCaseB (p.withTxPower Pt₂) := by
  have hPt₂ : 0 < Pt₂ := hPt₁.trans_le h12
  have hp₁ := hp.withTxPower hPt₁
  have hp₂ := hp.withTxPower hPt₂
  have hR : 0 < p.radius := hp.2.1
  rw [repairedJspLowerCaseB_def, repairedJspLowerCaseB_def]
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (summable_repairedJspLowerCaseB_term hp₁) (summable_repairedJspLowerCaseB_term hp₂)
  split_ifs with hk
  · refine mul_le_mul_of_nonneg_left ?_ (diskPoissonPMF_nonneg hp.1.le p.radius k)
    rw [← integral_diskSampleMeasure_condFadingProbLower hp₁ hk 0,
      ← integral_diskSampleMeasure_condFadingProbLower hp₂ hk 0]
    have hm : 1 ≤ k - 1 := by omega
    have hint₁ := integrable_diskSampleMeasure_of_uncurry hR hk 0
      (measurable_uncurry_condFadingProbLower (p.withTxPower Pt₁) hm)
      (fun x y ↦ ⟨(condFadingProb_bounds (p.withTxPower Pt₁) hm x y).1,
        (condFadingProb_bounds (p.withTxPower Pt₁) hm x y).2.1⟩)
    have hint₂ := integrable_diskSampleMeasure_of_uncurry hR hk 0
      (measurable_uncurry_condFadingProbLower (p.withTxPower Pt₂) hm)
      (fun x y ↦ ⟨(condFadingProb_bounds (p.withTxPower Pt₂) hm x y).1,
        (condFadingProb_bounds (p.withTxPower Pt₂) hm x y).2.1⟩)
    refine integral_mono_ae hint₁ hint₂ ?_
    filter_upwards [ae_nearest_pos_and_le_farthest hR hk 0] with z ⟨hd₁, h1K⟩
    exact condFadingProbLower_withTxPower_mono hp hm h12 hd₁ (hd₁.trans_le h1K)
  · exact le_rfl

/-- Section V monotonicity of the repaired Theorem 3 lower bound `repairedJspLowerCaseC` with
respect to transmit power $0 < P_{t,1} \le P_{t,2}$. -/
theorem repairedJspLowerCaseC_withTxPower_mono {p : NetworkParams} (hp : p.IsPositive)
    {Pt₁ Pt₂ : ℝ} (hPt₁ : 0 < Pt₁) (h12 : Pt₁ ≤ Pt₂) :
    repairedJspLowerCaseC (p.withTxPower Pt₁) ≤
      repairedJspLowerCaseC (p.withTxPower Pt₂) := by
  have hPt₂ : 0 < Pt₂ := hPt₁.trans_le h12
  have hp₁ := hp.withTxPower hPt₁
  have hp₂ := hp.withTxPower hPt₂
  have hR : 0 < p.radius := hp.2.1
  rw [repairedJspLowerCaseC_def, repairedJspLowerCaseC_def]
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (summable_repairedJspLowerCaseC_term hp₁) (summable_repairedJspLowerCaseC_term hp₂)
  by_cases hk : 2 ≤ k <;> [skip; rw [ite_eq_right hk, ite_eq_right hk]]
  rw [ite_eq_left hk, ite_eq_left hk]
  refine mul_le_mul_of_nonneg_left ?_ (diskPoissonPMF_nonneg hp.1.le p.radius k)
  rw [← integral_diskSampleMeasure_condFadingProbCaseC hp₁ hk 0,
    ← integral_diskSampleMeasure_condFadingProbCaseC hp₂ hk 0]
  have hm : 1 ≤ k - 1 := by omega
  have hint₁ := integrable_diskSampleMeasure_of_nearest hR hk 0
    (measurable_condFadingProbCaseC (p.withTxPower Pt₁) hm)
    (fun x ↦ ⟨(condFadingProb_bounds (p.withTxPower Pt₁) hm x x).2.2.2.2.1,
      (condFadingProb_bounds (p.withTxPower Pt₁) hm x x).2.2.2.2.2⟩)
  have hint₂ := integrable_diskSampleMeasure_of_nearest hR hk 0
    (measurable_condFadingProbCaseC (p.withTxPower Pt₂) hm)
    (fun x ↦ ⟨(condFadingProb_bounds (p.withTxPower Pt₂) hm x x).2.2.2.2.1,
      (condFadingProb_bounds (p.withTxPower Pt₂) hm x x).2.2.2.2.2⟩)
  refine integral_mono_ae hint₁ hint₂ ?_
  filter_upwards [ae_nearest_pos_and_le_farthest hR hk 0] with z ⟨hd₁, _⟩
  exact condFadingProbCaseC_withTxPower_mono hp hm h12 hd₁

/-- Section V monotonicity of the repaired Theorem 2 upper bound `repairedJspUpper` with
respect to transmit power $0 < P_{t,1} \le P_{t,2}$. -/
theorem repairedJspUpper_withTxPower_mono {p : NetworkParams} (hp : p.IsPositive)
    {Pt₁ Pt₂ : ℝ} (hPt₁ : 0 < Pt₁) (h12 : Pt₁ ≤ Pt₂) :
    repairedJspUpper (p.withTxPower Pt₁) ≤
      repairedJspUpper (p.withTxPower Pt₂) := by
  have hPt₂ : 0 < Pt₂ := hPt₁.trans_le h12
  have hp₁ := hp.withTxPower hPt₁
  have hp₂ := hp.withTxPower hPt₂
  have hR : 0 < p.radius := hp.2.1
  rw [repairedJspUpper_def, repairedJspUpper_def]
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (summable_repairedJspUpper_term hp₁) (summable_repairedJspUpper_term hp₂)
  split_ifs with hk
  · refine mul_le_mul_of_nonneg_left ?_ (diskPoissonPMF_nonneg hp.1.le p.radius k)
    rw [← integral_diskSampleMeasure_condFadingProbUpper hp₁ hk 0,
      ← integral_diskSampleMeasure_condFadingProbUpper hp₂ hk 0]
    have hm : 1 ≤ k - 1 := by omega
    have hint₁ := integrable_diskSampleMeasure_of_uncurry hR hk 0
      (measurable_uncurry_condFadingProbUpper (p.withTxPower Pt₁) hm)
      (fun x y ↦ ⟨(condFadingProb_bounds (p.withTxPower Pt₁) hm x y).2.2.1,
        (condFadingProb_bounds (p.withTxPower Pt₁) hm x y).2.2.2.1⟩)
    have hint₂ := integrable_diskSampleMeasure_of_uncurry hR hk 0
      (measurable_uncurry_condFadingProbUpper (p.withTxPower Pt₂) hm)
      (fun x y ↦ ⟨(condFadingProb_bounds (p.withTxPower Pt₂) hm x y).2.2.1,
        (condFadingProb_bounds (p.withTxPower Pt₂) hm x y).2.2.2.1⟩)
    refine integral_mono_ae hint₁ hint₂ ?_
    filter_upwards [ae_nearest_pos_and_le_farthest hR hk 0] with z ⟨hd₁, _⟩
    exact condFadingProbUpper_withTxPower_mono hp hm h12 hd₁
  · exact le_rfl

/-! ### Section V: Slot-Partitioning ($\xi$) Monotonicity and Linear vs. Non-Linear EH -/

/-- Section V link-rate monotonicity: on $(0, 1)$, increasing the energy-harvesting slot fraction
$\xi$ strictly decreases the information-transmission window $(1 - \xi)\tau$ and hence strictly
increases the required rate $r(\xi) = \sigma / ((1 - \xi)\tau)$. -/
theorem requiredRate_strictMono_slotFraction {p : NetworkParams} (hp : p.IsPositive)
    {ξ₁ ξ₂ : ℝ} (h12 : ξ₁ < ξ₂) (hξ₂ : ξ₂ < 1) :
    requiredRate (p.withSlotFraction ξ₁) < requiredRate (p.withSlotFraction ξ₂) := by
  have hτ : 0 < p.slotDuration := hp.2.2.2.2.2.2.1
  have hσ : 0 < p.packetBits := hp.2.2.2.2.2.2.2.2.2.2.1
  rw [requiredRate_def, requiredRate_def]
  simp only [NetworkParams.withSlotFraction_packetBits, NetworkParams.withSlotFraction_slotFraction,
    NetworkParams.withSlotFraction_slotDuration]
  have hden2 : 0 < (1 - ξ₂) * p.slotDuration := mul_pos (sub_pos.mpr hξ₂) hτ
  have hden_lt : (1 - ξ₂) * p.slotDuration < (1 - ξ₁) * p.slotDuration :=
    mul_lt_mul_of_pos_right (by linarith) hτ
  exact div_lt_div_of_pos_left hσ hden2 hden_lt

/-- Section V SIR-threshold monotonicity (line 458): the Shannon SIR threshold
$\beta(\xi) = 2^{\sigma / ((1 - \xi)\tau B)} - 1$ is strictly increasing in $\xi$ on $(-\infty, 1)$
and in particular on $(0, 1)$. -/
theorem sirThreshold_strictMono_slotFraction {p : NetworkParams} (hp : p.IsPositive)
    {ξ₁ ξ₂ : ℝ} (h12 : ξ₁ < ξ₂) (hξ₂ : ξ₂ < 1) :
    sirThreshold (p.withSlotFraction ξ₁) < sirThreshold (p.withSlotFraction ξ₂) := by
  have hB : 0 < p.bandwidth := hp.2.2.2.2.2.2.2.2.2.1
  rw [sirThreshold_def, sirThreshold_def]
  simp only [NetworkParams.withSlotFraction_bandwidth]
  have hr : requiredRate (p.withSlotFraction ξ₁) / p.bandwidth <
      requiredRate (p.withSlotFraction ξ₂) / p.bandwidth :=
    div_lt_div_of_pos_right (requiredRate_strictMono_slotFraction hp h12 hξ₂) hB
  have hrpow : (2 : ℝ) ^ (requiredRate (p.withSlotFraction ξ₁) / p.bandwidth) <
      (2 : ℝ) ^ (requiredRate (p.withSlotFraction ξ₂) / p.bandwidth) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hr
  linarith

/-- Pathwise monotonicity of `linearHarvestedEnergy` with respect to the energy-harvesting slot
fraction $\xi$. -/
theorem linearHarvestedEnergy_withSlotFraction_mono {p : NetworkParams} (hp : p.IsPositive)
    {ξ₁ ξ₂ : ℝ} (h12 : ξ₁ ≤ ξ₂) (s : FadingDiskState) (hk : 0 < s.count)
    (hfad : ∀ i, 0 ≤ s.fadingGains i) (hd : ∀ i, 0 < txDist s i) :
    linearHarvestedEnergy (p.withSlotFraction ξ₁) s hk ≤
      linearHarvestedEnergy (p.withSlotFraction ξ₂) s hk := by
  have hPt : 0 < p.txPower := hp.2.2.2.1
  have hη : 0 < p.efficiency := hp.2.2.2.2.1
  have hτ : 0 < p.slotDuration := hp.2.2.2.2.2.2.1
  have hpr : 0 ≤ totalReceivedPower (p.withSlotFraction ξ₁) s hk := by
    rw [totalReceivedPower_def, signalPower_def, interferencePower_def]
    simp only [NetworkParams.withSlotFraction_txPower, NetworkParams.withSlotFraction_pathLoss]
    refine add_nonneg (mul_nonneg (mul_nonneg hPt.le (hfad _))
      (Real.rpow_nonneg (hd _).le _))
      (mul_nonneg hPt.le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hfad i) (Real.rpow_nonneg (hd i).le _)))
  have heq : totalReceivedPower (p.withSlotFraction ξ₂) s hk =
      totalReceivedPower (p.withSlotFraction ξ₁) s hk := rfl
  rw [linearHarvestedEnergy_def, linearHarvestedEnergy_def, heq]
  simp only [NetworkParams.withSlotFraction_efficiency, NetworkParams.withSlotFraction_slotFraction,
    NetworkParams.withSlotFraction_slotDuration]
  refine mul_le_mul_of_nonneg_right ?_ hpr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hη.le) hτ.le

/-- Section V linear vs. non-linear EH comparison (line 437, Fig. 4): under the fixed-threshold
non-linear harvesting model `nonlinearHarvestedEnergyThreshold`, linear EH always yields at least as
large a joint success probability as non-linear EH. -/
theorem jointSuccessProbNonlinear_le_jointSuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams}
    (hp : p.IsPositive) (pSens pSat : ℝ) (hdisk : ∀ ω, (state ω).InDisk p.radius) :
    jointSuccessProbNonlinear P state p pSens pSat ≤ jointSuccessProb P state p := by
  rw [jointSuccessProbNonlinear_def, jointSuccessProb_def]
  refine measureReal_mono fun ω ⟨h2, hE, hS⟩ ↦ ⟨h2, ?_, hS⟩
  exact hE.trans_le
    (nonlinearHarvestedEnergyThreshold_le_linearHarvestedEnergy hp pSens pSat (hdisk ω) (by omega))

end Papers.arxiv_2501_10743
