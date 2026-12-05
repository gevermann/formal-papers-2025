module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lane P. Hughston, Levent A. Mengütürk,
   "Martingale Projections and Quantum Decoherence", arXiv:2509.19491 (v1),
   https://arxiv.org/abs/2509.19491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19491.QuantumDecoherence
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Counterexamples and Non-Vacuity Witness for Section 4 Strict Inequalities

Compiling counterexamples and a joint-hypothesis non-vacuity witness on genuine carriers for
Section 4 of Hughston and Mengütürk (`arXiv:2509.19491v1`,
`Martingale_Projections_arxiv_revised_3_Feb_2026.tex`),
accompanying `Papers/arxiv_2509_19491/README.md` (`## Formalization Notes`):

1. **Two-state martingale process (`Q = 2`, `M = 2`)**: on `Bool` with `fairCoinMeasure`,
   $\pi_{t_0} = (1/2, 1/2)$, $\pi_{t_1}(\mathrm{true}) = (3/4, 1/4)$,
   $\pi_{t_1}(\mathrm{false}) = (1/4, 3/4)$, and $\pi_{t_2} = \pi_{t_1}$ form a
   $(\nu, \mathcal{G})$-martingale with canonical endpoint martingale projections and
   $\mathbb{R}$-linearly independent $\{\pi_{t_m}^{(0)}, \pi_{t_m}^{(1)}\}$ ($m \ne 0$), yet
   equality holds at $k = 2$ in Propositions 4.2, 4.3, 4.5, and Corollary 4.6
   (`prop4_2_unrepaired_false`, `prop4_3_unrepaired_false`, `prop4_5_unrepaired_false`,
   `cor4_6_unrepaired_false`).
2. **Single-eigenstate system (`Q = 1`, `M = 1`)**: simplex normalization forces
   $\pi_{t_k}^{(0)} = 1$, which is $\mathbb{R}$-linearly independent, yet
   $\mathcal{S}_{t_0} = 0 = \mathbb{E}^{\nu^{[t_0, t_0]}}[\mathcal{S}_{t_1}]$ at $k = 1$
   (`prop4_3_oneState_unrepaired_false`).
3. **Joint-hypothesis non-vacuity witness (`strict_decoherence_and_infoGain_witness`)**: on
   $\Omega = \mathrm{Bool} \times \mathrm{Bool}$ with uniform measure, `Q = 2`, `M = 2`,
   $t = [0, 1, 2]$, and $\mathbb{H} = \mathbb{C}^2$, a symmetric two-step martingale walk
   satisfies all standing hypotheses, `hnot_prop`, and `hnot_meas` at every step $k \in \{0, 1\}$,
   yielding $\nu$-a.s. strict off-diagonal decoherence and strict Shannon–Wiener information gain
   via `process_martingale_decoherence_and_infoGain_strict`.

## Main declarations

- `fairCoinMeasure`, `counterexampleGrid`, `counterexampleBasis`, `counterexampleProb`,
  `counterexampleProb_linearIndependent`, `counterexampleProb_isWindowMartingale`,
  `counterexampleProb_in_martingaleProjectionSet`, `counterexample_offDiag_eq_at_second_step`,
  `counterexample_shannonInfo_eq_at_second_step`: two-state counterexample at $k = 2$.
- `singleStateProb`, `singleState_linearIndependent`, `singleState_shannonInfo_eq`: $Q = 1$
  counterexample at $k = 1$.
- `prop4_2_unrepaired_false`, `prop4_3_unrepaired_false`, `prop4_3_oneState_unrepaired_false`,
  `prop4_5_unrepaired_false`, `cor4_6_unrepaired_false`: negated universal disproofs.
- `strict_decoherence_and_infoGain_witness`: joint-hypothesis non-vacuity witness.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Real TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2509_19491

/-! ### Counterexample 1: Unconditional Linear Independence with Equality at $k = 2$ -/

section SecondStepCounterexample

/-- Fair coin probability measure on `Bool` assigning mass $1/2$ to `true` and `false`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

/-- Discrete time grid $t_0 = 0 < t_1 = 1 < t_2 = 2$. -/
def counterexampleGrid : Fin 3 → ℝ := fun k ↦ (k : ℝ)

theorem counterexampleGrid_strictMono : StrictMono counterexampleGrid :=
  fun _ _ hij ↦ Nat.cast_lt.mpr hij

/-- Orthonormal eigenbasis $\{|E^{(0)}\rangle, |E^{(1)}\rangle\}$ of
$\mathbb{H} = \mathbb{C}^2$. -/
noncomputable def counterexampleBasis : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  fun q ↦ EuclideanSpace.single q (1 : ℂ)

theorem counterexampleBasis_orthonormal : Orthonormal ℂ counterexampleBasis :=
  ⟨fun q ↦ by simp [counterexampleBasis],
   fun i j hij ↦ by simp [counterexampleBasis, EuclideanSpace.inner_single_left, hij]⟩

/-- Measurement probability process $\pi^{(q)}_{t_m}(\omega)$ on `Bool` for $m \in \{0, 1, 2\}$
and $q \in \{0, 1\}$:
- $\pi_{t_0} = (1/2, 1/2)$,
- $\pi_{t_1}(\mathrm{true}) = (3/4, 1/4)$, $\pi_{t_1}(\mathrm{false}) = (1/4, 3/4)$,
- $\pi_{t_2}(\omega) = \pi_{t_1}(\omega)$. -/
noncomputable def counterexampleProb : Fin 3 → Fin 2 → Bool → ℝ
  | 0, _, _ => 1 / 2
  | 1, 0, b => if b then 3 / 4 else 1 / 4
  | 1, 1, b => if b then 1 / 4 else 3 / 4
  | 2, 0, b => if b then 3 / 4 else 1 / 4
  | 2, 1, b => if b then 1 / 4 else 3 / 4

theorem counterexampleProb_measurable (m : Fin 3) (q : Fin 2) :
    Measurable (counterexampleProb m q) := Measurable.of_discrete

theorem counterexampleProb_nonneg (m : Fin 3) (q : Fin 2) (b : Bool) :
    0 ≤ counterexampleProb m q b := by
  fin_cases m <;> fin_cases q <;> cases b <;> norm_num [counterexampleProb]

theorem counterexampleProb_le_one (m : Fin 3) (q : Fin 2) (b : Bool) :
    counterexampleProb m q b ≤ 1 := by
  fin_cases m <;> fin_cases q <;> cases b <;> norm_num [counterexampleProb]

theorem counterexampleProb_sum (m : Fin 3) (b : Bool) :
    ∑ q : Fin 2, counterexampleProb m q b = 1 := by
  rw [Fin.sum_univ_two]; fin_cases m <;> cases b <;> norm_num [counterexampleProb]

/-- Unconditional linear independence over $\mathbb{R}$ of $\{\pi^{(0)}_{t_m}, \pi^{(1)}_{t_m}\}$
at both $m = 1$ ($t_1$) and $m = 2$ ($t_2$). -/
theorem counterexampleProb_linearIndependent (m : Fin 3) (hm : m ≠ 0) (a b : ℝ)
    (hrel : ∀ ω : Bool, a * counterexampleProb m 0 ω + b * counterexampleProb m 1 ω = 0) :
    a = 0 ∧ b = 0 := by
  have htrue := hrel true
  have hfalse := hrel false
  fin_cases m
  · exact absurd rfl hm
  · norm_num [counterexampleProb] at htrue hfalse; constructor <;> linarith
  · norm_num [counterexampleProb] at htrue hfalse; constructor <;> linarith

private lemma probProcess_eq_choose {Ω : Type*} {M Q : ℕ} {t : Fin (M + 1) → ℝ}
    (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (ht : StrictMono t)
    (s : discreteHorizon t) (q : Fin Q) :
    probProcess prob ht q s = prob (Classical.choose s.2) q :=
  funext fun ω ↦ (congrArg (fun u ↦ probProcess prob ht q u ω)
    (Subtype.ext (Classical.choose_spec s.2).symm)).trans (probProcess_apply _ _ _ _ _)

private lemma fairCoin_integral (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    ⟨by simp [ENNReal.inv_lt_top]⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    ⟨by simp [ENNReal.inv_lt_top]⟩
  rw [fairCoinMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private lemma counterexampleProb_one_integral (q : Fin 2) :
    ∫ b, counterexampleProb 1 q b ∂fairCoinMeasure = 1 / 2 := by
  rw [fairCoin_integral]; fin_cases q <;> norm_num [counterexampleProb]

private lemma counterexampleProb_two_eq_one (q : Fin 2) :
    counterexampleProb 2 q = counterexampleProb 1 q := by
  funext b; fin_cases q <;> cases b <;> rfl

private lemma counterexampleProb_sigma_zero_eq_bot :
    probWindowSigma counterexampleProb 0 0 = ⊥ := by
  refine le_antisymm (iSup_le fun q' ↦ iSup_le fun j ↦ ?_) bot_le
  have hj0 : j.1 = 0 := Fin.le_zero_iff.mp j.2.2
  have hconst : counterexampleProb j.1 q' = fun _ ↦ 1 / 2 := by rw [hj0]; rfl
  rw [hconst, MeasurableSpace.comap_const]

/-- Each coordinate process $\{\pi^{(q)}_{t_m}\}_{m=0}^2$ is a genuine $(\nu, \mathcal{G})$-window
martingale on $\mathbb{T} = \{0, 1, 2\}$. -/
theorem counterexampleProb_isWindowMartingale (q : Fin 2) :
    IsWindowMartingale fairCoinMeasure
      (systemWindowFiltration counterexampleProb counterexampleGrid_strictMono
        counterexampleProb_measurable)
      (discreteTime counterexampleGrid_strictMono 0)
      (probProcess counterexampleProb counterexampleGrid_strictMono q) := by
  refine ⟨fun _ ↦ Integrable.of_finite, fun {s₁ s₂} h0s₁ hs₁s₂ ↦ ?_⟩
  rcases s₁ with ⟨_, i, rfl⟩; rcases s₂ with ⟨_, j, rfl⟩
  have hij : i ≤ j := counterexampleGrid_strictMono.le_iff_le.mp hs₁s₂
  have hsigma := systemWindowFiltration_sigma_eq counterexampleProb
    counterexampleGrid_strictMono counterexampleProb_measurable (Fin.zero_le i)
  have hpp : ∀ m : Fin 3,
      probProcess counterexampleProb counterexampleGrid_strictMono q
        (discreteTime counterexampleGrid_strictMono m) = counterexampleProb m q :=
    fun m ↦ funext fun b ↦ probProcess_apply _ _ m q b
  change ∀ᵐ b ∂fairCoinMeasure,
    fairCoinMeasure[probProcess counterexampleProb counterexampleGrid_strictMono q
      (discreteTime counterexampleGrid_strictMono j) |
      (systemWindowFiltration counterexampleProb counterexampleGrid_strictMono
        counterexampleProb_measurable).sigma
        (discreteTime counterexampleGrid_strictMono 0)
        (discreteTime counterexampleGrid_strictMono i) h0s₁] b =
    probProcess counterexampleProb counterexampleGrid_strictMono q
      (discreteTime counterexampleGrid_strictMono i) b
  rw [hsigma]
  have hfin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  simp_rw [hpp]
  obtain rfl | hlt := eq_or_lt_of_le hij
  · rw [condExp_of_stronglyMeasurable (probWindowSigma_le_ambient counterexampleProb_measurable 0 i)
      (measurable_prob_of_mem_window counterexampleProb (Fin.zero_le i) le_rfl
        q).stronglyMeasurable Integrable.of_finite]
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hfin2] at hlt ⊢
    all_goals first
      | exact absurd hlt (by decide)
      | (rw [counterexampleProb_sigma_zero_eq_bot, condExp_bot]
         refine Filter.Eventually.of_forall fun _ ↦ ?_
         try rw [counterexampleProb_two_eq_one q]
         rw [counterexampleProb_one_integral q]; rfl)
      | (rw [counterexampleProb_two_eq_one q, condExp_of_stronglyMeasurable
           (probWindowSigma_le_ambient counterexampleProb_measurable 0 1)
           (measurable_prob_of_mem_window counterexampleProb (Fin.zero_le 1) le_rfl
             q).stronglyMeasurable Integrable.of_finite]
         exact Filter.Eventually.of_forall fun _ ↦ rfl)

/-- At step $k = 2$ ($t_2$ conditioned on $\mathcal{G}_{\mathbb{T}_{[t_0, t_1]}}$), the canonical
state projection belongs to $\mathbb{H}_{\nu,\mathcal{G}}$ (and hence to both
$\mathbb{H}^{(-)}_{\nu,\mathcal{G}}$ and $\mathbb{H}^{(+)}_{\nu,\mathcal{G}}$). -/
theorem counterexampleProb_in_martingaleProjectionSet (q : Fin 2) :
    canonicalStateProjection
      (probProcess counterexampleProb counterexampleGrid_strictMono q)
      (discreteTime counterexampleGrid_strictMono 2) ∈
    martingaleProjectionSet fairCoinMeasure
      (systemWindowFiltration counterexampleProb counterexampleGrid_strictMono
        counterexampleProb_measurable)
      (probProcess counterexampleProb counterexampleGrid_strictMono q)
      ((discreteTime_le_iff counterexampleGrid_strictMono).mpr (Fin.zero_le 1))
      (discreteTime counterexampleGrid_strictMono 2) := by
  rw [mem_martingaleProjectionSet_iff]
  exact (windowMartingale_iff_canonicalProjection fairCoinMeasure
    (systemWindowFiltration counterexampleProb counterexampleGrid_strictMono
      counterexampleProb_measurable) (discreteTime counterexampleGrid_strictMono 0)
    (fun ⟨_, j, rfl⟩ ↦ (discreteTime_le_iff counterexampleGrid_strictMono).mpr (Fin.zero_le j))
    (probProcess counterexampleProb counterexampleGrid_strictMono q)
      (fun _ ↦ Measurable.of_discrete)
    ⟨1, fun s ω ↦ by
      rw [congrFun (probProcess_eq_choose counterexampleProb counterexampleGrid_strictMono s q) ω,
        Real.norm_of_nonneg (counterexampleProb_nonneg _ q ω)]
      exact counterexampleProb_le_one _ q ω⟩).mp
    (counterexampleProb_isWindowMartingale q)
    ((discreteTime_le_iff counterexampleGrid_strictMono).mpr (Fin.zero_le 1))
    ((discreteTime_le_iff counterexampleGrid_strictMono).mpr (by decide : (1 : Fin 3) ≤ 2))

/-- Counterexample to strict off-diagonal decoherence at $k = 2$ in Proposition 4.2, Proposition
4.5, and
Corollary 4.6: despite unconditional linear independence of
$\pi^{(0)}_{t_2}, \pi^{(1)}_{t_2}$ and the martingale projection property, equality holds for
every $\omega \in \Omega$. -/
theorem counterexample_offDiag_eq_at_second_step (b : Bool) :
    ‖condDensityCoord fairCoinMeasure (fun _ ↦ 0) counterexampleProb ⟨1, by omega⟩ 0 1 b‖ =
      ‖densityCoord counterexampleBasis (fun _ ↦ 0)
        (fun q ↦ counterexampleProb 1 q b) 0 1‖ := by
  have h0 := measurable_prob_of_mem_window counterexampleProb (Fin.zero_le 1) le_rfl 0
  have h1 := measurable_prob_of_mem_window counterexampleProb (Fin.zero_le 1) le_rfl 1
  have hmeas : StronglyMeasurable[probWindowSigma counterexampleProb 0 1]
      (fun ω' ↦ Real.sqrt (counterexampleProb 2 0 ω' * counterexampleProb 2 1 ω')) :=
    (((counterexampleProb_two_eq_one 0 ▸ h0).mul
      (counterexampleProb_two_eq_one 1 ▸ h1)).sqrt).stronglyMeasurable
  have hce := condExp_of_stronglyMeasurable
    (probWindowSigma_le_ambient counterexampleProb_measurable 0 1) hmeas
    (Integrable.of_finite : Integrable _ fairCoinMeasure)
  rw [condDensityCoord_def]
  change ‖Complex.exp (Complex.I * ((0 : ℂ) - 0)) *
      (fairCoinMeasure[fun ω' ↦
        Real.sqrt (counterexampleProb 2 0 ω' * counterexampleProb 2 1 ω') |
        probWindowSigma counterexampleProb 0 1] b : ℂ)‖ = _
  rw [hce, counterexampleProb_two_eq_one 0, counterexampleProb_two_eq_one 1]
  simp only [sub_self, mul_zero, Complex.exp_zero, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_densityCoord_eq counterexampleBasis_orthonormal (fun _ ↦ 0)
    (fun q ↦ counterexampleProb_nonneg 1 q b) 0 1]

/-- Counterexample to strict Shannon–Wiener information gain at $k = 2$ in Proposition 4.3,
Proposition 4.5, and
Corollary 4.6: equality holds for every $\omega \in \Omega$. -/
theorem counterexample_shannonInfo_eq_at_second_step (b : Bool) :
    fairCoinMeasure[fun ω' ↦ shannonInfo (fun q ↦ counterexampleProb 2 q ω') |
      probWindowSigma counterexampleProb 0 1] b =
      shannonInfo (fun q ↦ counterexampleProb 1 q b) := by
  have hfn : (fun ω' ↦ shannonInfo (fun q ↦ counterexampleProb 2 q ω')) =
      fun ω' ↦ shannonInfo (fun q ↦ counterexampleProb 1 q ω') :=
    funext fun ω' ↦ by simp only [shannonInfo_def, counterexampleProb_two_eq_one]
  change fairCoinMeasure[fun ω' ↦ shannonInfo (fun q ↦ counterexampleProb 2 q ω') |
    probWindowSigma counterexampleProb 0 1] b = _
  rw [hfn]
  have hmeas : StronglyMeasurable[probWindowSigma counterexampleProb 0 1]
      (fun ω' ↦ shannonInfo (fun q ↦ counterexampleProb 1 q ω')) := by
    simp_rw [shannonInfo_def, Fin.sum_univ_two]
    have h0 := measurable_prob_of_mem_window counterexampleProb (Fin.zero_le 1) le_rfl 0
    have h1 := measurable_prob_of_mem_window counterexampleProb (Fin.zero_le 1) le_rfl 1
    exact ((h0.mul h0.log).add (h1.mul h1.log)).stronglyMeasurable
  rw [condExp_of_stronglyMeasurable (probWindowSigma_le_ambient counterexampleProb_measurable 0 1)
    hmeas (Integrable.of_finite : Integrable _ fairCoinMeasure)]

end SecondStepCounterexample

/-! ### Counterexample 2: Single-Eigenstate System ($Q = 1$) in Proposition 4.3 -/

section SingleStateCounterexample

/-- Single-eigenstate probability process ($Q = 1$, $M = 1$) on `Unit`, where simplex
normalization $\sum_{q \in \{0\}} \pi^{(q)}_{t_m} = 1$ forces $\pi^{(0)}_{t_m} = 1$. -/
def singleStateProb : Fin 2 → Fin 1 → Unit → ℝ := fun _ _ _ ↦ 1

/-- For $Q = 1$, $\{\pi^{(0)}_{t_1}\}$ is unconditionally linearly independent over $\mathbb{R}$. -/
theorem singleState_linearIndependent (c : Fin 1 → ℝ)
    (hrel : ∀ u : Unit, ∑ q : Fin 1, c q * singleStateProb 1 q u = 0) :
    c = 0 := by
  funext q; fin_cases q; simpa [singleStateProb] using hrel ()

/-- Counterexample to strict information gain when $Q = 1$ in Proposition 4.3:
$\mathcal{S}_{t_0} = 0 =
\mathbb{E}^{\nu^{[t_0, t_0]}}[\mathcal{S}_{t_1}]$ even at $k = 1$. -/
theorem singleState_shannonInfo_eq :
    (Measure.dirac ())[fun u' ↦ shannonInfo (fun q ↦ singleStateProb 1 q u') |
      probWindowSigma singleStateProb 0 0] () =
      shannonInfo (fun q ↦ singleStateProb 0 q ()) := by
  have hinfo : ∀ m : Fin 2, ∀ u : Unit, shannonInfo (fun q ↦ singleStateProb m q u) = 0 :=
    fun m u ↦ by simp [shannonInfo_def, singleStateProb]
  simp_rw [hinfo]
  change (Measure.dirac ())[0 | probWindowSigma singleStateProb 0 0] () = 0
  rw [condExp_zero]; rfl

end SingleStateCounterexample

/-! ### Explicit Negated Universal Disproofs of Un-Repaired Section 4 Statements -/

section UnrepairedDisproofs

private lemma forall_of_ae_fairCoin {P : Bool → Prop}
    (hP : ∀ᵐ b ∂fairCoinMeasure, P b) (b : Bool) : P b := by
  by_contra hnot
  have hle : fairCoinMeasure {b} ≤ fairCoinMeasure {x | ¬ P x} :=
    measure_mono fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hnot
  have hsing : fairCoinMeasure {b} = 1 / 2 := by cases b <;> simp [fairCoinMeasure]
  rw [ae_iff] at hP; rw [hP, nonpos_iff_eq_zero, hsing] at hle; norm_num at hle

private lemma apply_of_ae_dirac {P : Unit → Prop}
    (hP : ∀ᵐ u ∂(Measure.dirac ()), P u) : P () := by
  by_contra hnot
  have hle : (Measure.dirac ()) {()} ≤ (Measure.dirac ()) {x | ¬ P x} :=
    measure_mono fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hnot
  rw [ae_iff] at hP; rw [hP, nonpos_iff_eq_zero] at hle; simp at hle

private lemma counterexampleProb_ae_linearIndependent (m : Fin 3) (hm : m ≠ 0) (c : Fin 2 → ℝ)
    (hrel : (fun ω ↦ ∑ q : Fin 2, c q * counterexampleProb m q ω) =ᵐ[fairCoinMeasure] 0) :
    c = 0 := by
  obtain ⟨h0, h1⟩ := counterexampleProb_linearIndependent m hm (c 0) (c 1) fun ω ↦ by
    simpa [Fin.sum_univ_two] using forall_of_ae_fairCoin hrel ω
  funext q; fin_cases q <;> simp [h0, h1]

private noncomputable def counterexampleGamma (q : Fin 2) :
    RandomPathTransformation Bool ℝ (discreteHorizon counterexampleGrid) :=
  canonicalStateProjection
    (probProcess counterexampleProb counterexampleGrid_strictMono q)
    (discreteTime counterexampleGrid_strictMono 2)

private lemma counterexampleGamma_eval (q : Fin 2) :
    evalProjection (counterexampleGamma q)
      (probProcess counterexampleProb counterexampleGrid_strictMono q)
      ((discreteTime_le_iff counterexampleGrid_strictMono).mpr (Fin.zero_le 1)) =
      counterexampleProb 2 q :=
  funext fun b ↦ probProcess_apply counterexampleProb counterexampleGrid_strictMono 2 q b

private lemma counterexampleProb_isMartingaleProjection (q : Fin 2) :
    IsMartingaleProjection fairCoinMeasure
      (systemWindowFiltration counterexampleProb counterexampleGrid_strictMono
        counterexampleProb_measurable)
      (counterexampleGamma q)
      (probProcess counterexampleProb counterexampleGrid_strictMono q)
      ((discreteTime_le_iff counterexampleGrid_strictMono).mpr (Fin.zero_le 1))
      (discreteTime counterexampleGrid_strictMono 2) :=
  (mem_martingaleProjectionSet_iff).mp (counterexampleProb_in_martingaleProjectionSet q)

private lemma specialize_counterexample
    {P : ∀ (t : Fin 3 → ℝ), StrictMono t → (Fin 2 → EuclideanSpace ℂ (Fin 2)) → (Fin 2 → ℝ) →
      ∀ (prob : Fin 3 → Fin 2 → Bool → ℝ), (∀ m q, Measurable (prob m q)) → Prop}
    (h : ∀ (t : Fin 3 → ℝ), t 0 = 0 → ∀ (ht : StrictMono t)
      (eigenstate : Fin 2 → EuclideanSpace ℂ (Fin 2)), Orthonormal ℂ eigenstate →
      ∀ (phase : Fin 2 → ℝ) (prob : Fin 3 → Fin 2 → Bool → ℝ)
      (hprob_meas : ∀ m q, Measurable (prob m q)),
      (∀ m q ω, 0 ≤ prob m q ω) → (∀ m q ω, prob m q ω ≤ 1) →
      (∀ m ω, ∑ q : Fin 2, prob m q ω = 1) → (∃ p₀ : Fin 2 → ℝ, ∀ q ω, prob 0 q ω = p₀ q) →
      (∀ m : Fin 3, m ≠ 0 → ∀ c : Fin 2 → ℝ,
        (fun ω ↦ ∑ q : Fin 2, c q * prob m q ω) =ᵐ[fairCoinMeasure] 0 → c = 0) →
      P t ht eigenstate phase prob hprob_meas) :
    P counterexampleGrid counterexampleGrid_strictMono counterexampleBasis (fun _ ↦ 0)
      counterexampleProb counterexampleProb_measurable :=
  h counterexampleGrid (by simp [counterexampleGrid]) counterexampleGrid_strictMono
    counterexampleBasis counterexampleBasis_orthonormal (fun _ ↦ 0) counterexampleProb
    counterexampleProb_measurable counterexampleProb_nonneg counterexampleProb_le_one
    counterexampleProb_sum ⟨fun _ ↦ 1 / 2, fun _ _ ↦ rfl⟩ counterexampleProb_ae_linearIndependent

/-- Disproof of the literal un-repaired Proposition 4.2 at general
$k$. -/
theorem prop4_2_unrepaired_false :
    ¬ (∀ (Ω H : Type) [m₀ : MeasurableSpace Ω] (ν : Measure[m₀] Ω) [IsProbabilityMeasure ν]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
      (M Q : ℕ) [NeZero M], 2 ≤ Q → ∀ (t : Fin (M + 1) → ℝ), t 0 = 0 → ∀ (ht : StrictMono t)
      (eigenstate : Fin Q → H), Orthonormal ℂ eigenstate → ∀ (phase : Fin Q → ℝ)
      (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (hprob_meas : ∀ m q, Measurable[m₀] (prob m q)),
      (∀ m q ω, 0 ≤ prob m q ω) → (∀ m q ω, prob m q ω ≤ 1) →
      (∀ m ω, ∑ q : Fin Q, prob m q ω = 1) → (∃ p₀ : Fin Q → ℝ, ∀ q ω, prob 0 q ω = p₀ q) →
      (∀ m : Fin (M + 1), m ≠ 0 → ∀ c : Fin Q → ℝ,
        (fun ω ↦ ∑ q : Fin Q, c q * prob m q ω) =ᵐ[ν] 0 → c = 0) →
      ∀ (k : Fin M) (Γ : Fin Q → RandomPathTransformation Ω ℝ (discreteHorizon t)),
      (∀ q : Fin Q, evalProjection (Γ q) (probProcess prob ht q)
        ((discreteTime_le_iff ht).mpr (Fin.zero_le k.castSucc)) = prob k.succ q) →
      (∀ q : Fin Q, IsSupermartingaleProjection ν (systemWindowFiltration prob ht hprob_meas)
        (Γ q) (probProcess prob ht q) ((discreteTime_le_iff ht).mpr (Fin.zero_le k.castSucc))
        (discreteTime ht k.succ)) →
      ∀ i j : Fin Q, i ≠ j → ∀ᵐ ω ∂ν, ‖condDensityCoord ν phase prob k i j ω‖ <
        ‖densityCoord eigenstate phase (fun q ↦ prob k.castSucc q ω) i j‖) := by
  intro h
  have hae := specialize_counterexample (h Bool (EuclideanSpace ℂ (Fin 2)) fairCoinMeasure 2 2
    le_rfl) ⟨1, by decide⟩ counterexampleGamma counterexampleGamma_eval
    (fun q ↦ have hm := counterexampleProb_isMartingaleProjection q
      ⟨hm.le_right, hm.isBoundednessPreserving, hm.integrable,
        hm.condExp_eq.mono fun _ hb ↦ le_of_eq hb⟩)
    0 1 (by decide)
  exact lt_irrefl _ ((forall_of_ae_fairCoin hae true).trans_eq
    (counterexample_offDiag_eq_at_second_step true).symm)

/-- Disproof of the literal un-repaired Proposition 4.3 at general
$k$ (even with `2 ≤ Q`). -/
theorem prop4_3_unrepaired_false :
    ¬ (∀ (Ω H : Type) [m₀ : MeasurableSpace Ω] (ν : Measure[m₀] Ω) [IsProbabilityMeasure ν]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
      (M Q : ℕ) [NeZero M], 2 ≤ Q → ∀ (t : Fin (M + 1) → ℝ), t 0 = 0 → ∀ (ht : StrictMono t)
      (eigenstate : Fin Q → H), Orthonormal ℂ eigenstate → (Fin Q → ℝ) →
      ∀ (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (hprob_meas : ∀ m q, Measurable[m₀] (prob m q)),
      (∀ m q ω, 0 ≤ prob m q ω) → (∀ m q ω, prob m q ω ≤ 1) →
      (∀ m ω, ∑ q : Fin Q, prob m q ω = 1) → (∃ p₀ : Fin Q → ℝ, ∀ q ω, prob 0 q ω = p₀ q) →
      (∀ m : Fin (M + 1), m ≠ 0 → ∀ c : Fin Q → ℝ,
        (fun ω ↦ ∑ q : Fin Q, c q * prob m q ω) =ᵐ[ν] 0 → c = 0) →
      ∀ (k : Fin M) (Γ : Fin Q → RandomPathTransformation Ω ℝ (discreteHorizon t)),
      (∀ q : Fin Q, evalProjection (Γ q) (probProcess prob ht q)
        ((discreteTime_le_iff ht).mpr (Fin.zero_le k.castSucc)) = prob k.succ q) →
      (∀ q : Fin Q, IsSubmartingaleProjection ν (systemWindowFiltration prob ht hprob_meas)
        (Γ q) (probProcess prob ht q) ((discreteTime_le_iff ht).mpr (Fin.zero_le k.castSucc))
        (discreteTime ht k.succ)) →
      ∀ᵐ ω ∂ν, shannonInfo (fun q ↦ prob k.castSucc q ω) <
        ν[fun ω' ↦ shannonInfo (fun q ↦ prob k.succ q ω') |
          probWindowSigma prob 0 k.castSucc] ω) := by
  intro h
  have hae := specialize_counterexample (h Bool (EuclideanSpace ℂ (Fin 2)) fairCoinMeasure 2 2
    le_rfl) ⟨1, by decide⟩ counterexampleGamma counterexampleGamma_eval
    (fun q ↦ have hm := counterexampleProb_isMartingaleProjection q
      ⟨hm.le_right, hm.isBoundednessPreserving, hm.integrable,
        hm.condExp_eq.mono fun _ hb ↦ ge_of_eq hb⟩)
  exact lt_irrefl _ ((forall_of_ae_fairCoin hae true).trans_eq
    (counterexample_shannonInfo_eq_at_second_step true))

/-- Disproof of the literal un-repaired Proposition 4.3 when
$Q = 1$ even at $k = 1$ ($t_0 \mapsto t_1$). -/
theorem prop4_3_oneState_unrepaired_false :
    ¬ (∀ (Ω H : Type) [m₀ : MeasurableSpace Ω] (ν : Measure[m₀] Ω) [IsProbabilityMeasure ν]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
      (M : ℕ) [NeZero M] (t : Fin (M + 1) → ℝ), t 0 = 0 → ∀ (ht : StrictMono t)
      (eigenstate : Fin 1 → H), Orthonormal ℂ eigenstate → (Fin 1 → ℝ) →
      ∀ (prob : Fin (M + 1) → Fin 1 → Ω → ℝ) (hprob_meas : ∀ m q, Measurable[m₀] (prob m q)),
      (∀ m q ω, 0 ≤ prob m q ω) → (∀ m q ω, prob m q ω ≤ 1) →
      (∀ m ω, ∑ q : Fin 1, prob m q ω = 1) → (∃ p₀ : Fin 1 → ℝ, ∀ q ω, prob 0 q ω = p₀ q) →
      (∀ m : Fin (M + 1), m ≠ 0 → ∀ c : Fin 1 → ℝ,
        (fun ω ↦ ∑ q : Fin 1, c q * prob m q ω) =ᵐ[ν] 0 → c = 0) →
      ∀ (Γ : Fin 1 → RandomPathTransformation Ω ℝ (discreteHorizon t)),
      let k₀ : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
      (∀ q : Fin 1, evalProjection (Γ q) (probProcess prob ht q)
        ((discreteTime_le_iff ht).mpr (Fin.zero_le k₀.castSucc)) = prob k₀.succ q) →
      (∀ q : Fin 1, IsSubmartingaleProjection ν (systemWindowFiltration prob ht hprob_meas)
        (Γ q) (probProcess prob ht q) ((discreteTime_le_iff ht).mpr (Fin.zero_le k₀.castSucc))
        (discreteTime ht k₀.succ)) →
      ∀ᵐ ω ∂ν, shannonInfo (fun q ↦ prob k₀.castSucc q ω) <
        ν[fun ω' ↦ shannonInfo (fun q ↦ prob k₀.succ q ω') |
          probWindowSigma prob 0 k₀.castSucc] ω) := by
  intro h
  let g : Fin 2 → ℝ := fun k ↦ (k : ℝ)
  have hg : StrictMono g := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  let basis : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun q ↦ EuclideanSpace.single q (1 : ℂ)
  have horth : Orthonormal ℂ basis := ⟨fun q ↦ by simp [basis],
    fun i j hij ↦ by simp [basis, EuclideanSpace.inner_single_left, hij]⟩
  have hmeas : ∀ m q, Measurable (singleStateProb m q) := fun _ _ ↦ Measurable.of_discrete
  let Γ : Fin 1 → RandomPathTransformation Unit ℝ (discreteHorizon g) :=
    fun q ↦ canonicalStateProjection (probProcess singleStateProb hg q) (discreteTime hg 1)
  have hsub : ∀ q : Fin 1, IsSubmartingaleProjection (Measure.dirac ())
      (systemWindowFiltration singleStateProb hg hmeas) (Γ q)
      (probProcess singleStateProb hg q) ((discreteTime_le_iff hg).mpr (Fin.zero_le 0))
      (discreteTime hg 1) := fun q ↦ by
    refine ⟨(discreteTime_le_iff hg).mpr (by decide : (0 : Fin 2) ≤ 1),
      canonicalStateProjection_isBoundednessPreserving _ _ (fun _ ↦ Measurable.of_discrete)
        ⟨1, fun s u ↦ by
          rw [congrFun (probProcess_eq_choose singleStateProb hg s q) u]
          norm_num [singleStateProb]⟩
        ((discreteTime_le_iff hg).mpr (Fin.zero_le 0)) (discreteTime hg 1),
      Integrable.of_finite, ?_⟩
    rw [systemWindowFiltration_sigma_eq singleStateProb hg hmeas (le_refl (0 : Fin 2))]
    change ∀ᵐ u ∂(Measure.dirac ()),
      (1 : ℝ) ≤ (Measure.dirac ())[fun _ ↦ (1 : ℝ) | probWindowSigma singleStateProb 0 0] u
    rw [condExp_const (probWindowSigma_le_ambient hmeas 0 0) (1 : ℝ)]
    exact Filter.Eventually.of_forall fun _ ↦ le_rfl
  have hae := h Unit (EuclideanSpace ℂ (Fin 1)) (Measure.dirac ()) 1 g (by simp [g]) hg basis
    horth (fun _ ↦ 0) singleStateProb hmeas (fun _ _ _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp [singleStateProb]) ⟨fun _ ↦ 1, fun _ _ ↦ rfl⟩
    (fun _ _ c hrel ↦ funext fun q ↦ by
      fin_cases q; simpa [singleStateProb] using apply_of_ae_dirac hrel)
    Γ (fun q ↦ funext fun u ↦ probProcess_apply singleStateProb hg 1 q u) hsub
  exact lt_irrefl _ ((apply_of_ae_dirac hae).trans_eq singleState_shannonInfo_eq)

/-- Disproof of the literal un-repaired Proposition 4.5
at general $k$. -/
theorem prop4_5_unrepaired_false :
    ¬ (∀ (Ω H : Type) [m₀ : MeasurableSpace Ω] (ν : Measure[m₀] Ω) [IsProbabilityMeasure ν]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
      (M Q : ℕ) [NeZero M], 2 ≤ Q → ∀ (t : Fin (M + 1) → ℝ), t 0 = 0 → ∀ (ht : StrictMono t)
      (eigenstate : Fin Q → H), Orthonormal ℂ eigenstate → ∀ (phase : Fin Q → ℝ)
      (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (hprob_meas : ∀ m q, Measurable[m₀] (prob m q)),
      (∀ m q ω, 0 ≤ prob m q ω) → (∀ m q ω, prob m q ω ≤ 1) →
      (∀ m ω, ∑ q : Fin Q, prob m q ω = 1) → (∃ p₀ : Fin Q → ℝ, ∀ q ω, prob 0 q ω = p₀ q) →
      (∀ m : Fin (M + 1), m ≠ 0 → ∀ c : Fin Q → ℝ,
        (fun ω ↦ ∑ q : Fin Q, c q * prob m q ω) =ᵐ[ν] 0 → c = 0) →
      ∀ (k : Fin M) (Γ : Fin Q → RandomPathTransformation Ω ℝ (discreteHorizon t)),
      (∀ q : Fin Q, evalProjection (Γ q) (probProcess prob ht q)
        ((discreteTime_le_iff ht).mpr (Fin.zero_le k.castSucc)) = prob k.succ q) →
      (∀ q : Fin Q, IsMartingaleProjection ν (systemWindowFiltration prob ht hprob_meas)
        (Γ q) (probProcess prob ht q) ((discreteTime_le_iff ht).mpr (Fin.zero_le k.castSucc))
        (discreteTime ht k.succ)) →
      (∀ i j : Fin Q, i ≠ j → ∀ᵐ ω ∂ν, ‖condDensityCoord ν phase prob k i j ω‖ <
        ‖densityCoord eigenstate phase (fun q ↦ prob k.castSucc q ω) i j‖) ∧
      (∀ᵐ ω ∂ν, shannonInfo (fun q ↦ prob k.castSucc q ω) <
        ν[fun ω' ↦ shannonInfo (fun q ↦ prob k.succ q ω') |
          probWindowSigma prob 0 k.castSucc] ω)) := by
  intro h
  have hres := specialize_counterexample (h Bool (EuclideanSpace ℂ (Fin 2)) fairCoinMeasure 2 2
    le_rfl) ⟨1, by decide⟩ counterexampleGamma counterexampleGamma_eval
    counterexampleProb_isMartingaleProjection
  exact lt_irrefl _ ((forall_of_ae_fairCoin hres.2 true).trans_eq
    (counterexample_shannonInfo_eq_at_second_step true))

/-- Disproof of the literal un-repaired Corollary 4.6: even when
every coordinate $\{\pi^{(q)}_{t_k}\}_{t_k \in \mathbb{T}}$ is a $(\nu, \mathcal{G})$-martingale
and unconditionally linearly independent over $\mathbb{R}$ for $m \ne 0$, strict decoherence and
strict information gain fail at step $k = 2$. -/
theorem cor4_6_unrepaired_false :
    ¬ (∀ (Ω H : Type) [m₀ : MeasurableSpace Ω] (ν : Measure[m₀] Ω) [IsProbabilityMeasure ν]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
      (M Q : ℕ) [NeZero M], 2 ≤ Q → ∀ (t : Fin (M + 1) → ℝ), t 0 = 0 → ∀ (ht : StrictMono t)
      (eigenstate : Fin Q → H), Orthonormal ℂ eigenstate → ∀ (phase : Fin Q → ℝ)
      (prob : Fin (M + 1) → Fin Q → Ω → ℝ) (hprob_meas : ∀ m q, Measurable[m₀] (prob m q)),
      (∀ m q ω, 0 ≤ prob m q ω) → (∀ m q ω, prob m q ω ≤ 1) →
      (∀ m ω, ∑ q : Fin Q, prob m q ω = 1) → (∃ p₀ : Fin Q → ℝ, ∀ q ω, prob 0 q ω = p₀ q) →
      (∀ m : Fin (M + 1), m ≠ 0 → ∀ c : Fin Q → ℝ,
        (fun ω ↦ ∑ q : Fin Q, c q * prob m q ω) =ᵐ[ν] 0 → c = 0) →
      (∀ q : Fin Q, IsWindowMartingale ν
        (systemWindowFiltration prob ht hprob_meas) (discreteTime ht 0) (probProcess prob ht q)) →
      (∀ (k : Fin M) (i j : Fin Q), i ≠ j → ∀ᵐ ω ∂ν, ‖condDensityCoord ν phase prob k i j ω‖ <
        ‖densityCoord eigenstate phase (fun q ↦ prob k.castSucc q ω) i j‖) ∧
      (∀ k : Fin M, ∀ᵐ ω ∂ν, shannonInfo (fun q ↦ prob k.castSucc q ω) <
        ν[fun ω' ↦ shannonInfo (fun q ↦ prob k.succ q ω') |
          probWindowSigma prob 0 k.castSucc] ω)) := by
  intro h
  have hres := specialize_counterexample (h Bool (EuclideanSpace ℂ (Fin 2)) fairCoinMeasure 2 2
    le_rfl) counterexampleProb_isWindowMartingale
  exact lt_irrefl _ ((forall_of_ae_fairCoin (hres.2 ⟨1, by decide⟩) true).trans_eq
    (counterexample_shannonInfo_eq_at_second_step true))

end UnrepairedDisproofs

/-! ### Positive Joint-Hypothesis Non-Vacuity Witness -/

section NonVacuityWitness

private noncomputable def witnessMeasure : Measure (Bool × Bool) :=
  (1 / 4 : ℝ≥0∞) • (Measure.count : Measure (Bool × Bool))

private lemma witnessMeasure_isProbability : IsProbabilityMeasure witnessMeasure := ⟨by
  rw [witnessMeasure, smul_apply, smul_eq_mul, Measure.count_univ]
  norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma witnessMeasure_singleton (ω : Bool × Bool) : witnessMeasure {ω} = 1 / 4 := by
  rw [witnessMeasure, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

private lemma forall_of_ae_witnessMeasure {P : Bool × Bool → Prop}
    (hP : ∀ᵐ ω ∂witnessMeasure, P ω) (ω : Bool × Bool) : P ω := by
  by_contra hnot
  have hle : witnessMeasure {ω} ≤ witnessMeasure {x | ¬ P x} :=
    measure_mono fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hnot
  rw [ae_iff] at hP; rw [hP, nonpos_iff_eq_zero, witnessMeasure_singleton] at hle; norm_num at hle

private lemma witnessMeasure_integral (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂witnessMeasure =
      (1 / 4 : ℝ) * (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
  have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProbability
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ ω : Bool × Bool, witnessMeasure.real {ω} = (1 / 4 : ℝ) := fun ω ↦ by
    simp [Measure.real, witnessMeasure_singleton]
  simp_rw [hreal, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]; ring

private def witnessGrid : Fin 3 → ℝ := ![0, 1, 2]

private lemma witnessGrid_strictMono : StrictMono witnessGrid := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [witnessGrid]

private noncomputable def witnessBasis : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  fun q ↦ EuclideanSpace.single q (1 : ℂ)

private lemma witnessBasis_orthonormal : Orthonormal ℂ witnessBasis :=
  ⟨fun q ↦ by simp [witnessBasis],
   fun i j hij ↦ by simp [witnessBasis, EuclideanSpace.inner_single_left, hij]⟩

private noncomputable def witnessProb : Fin 3 → Fin 2 → Bool × Bool → ℝ
  | 0, _, _ => 1 / 2
  | 1, 0, (b₁, _) => if b₁ then 3 / 4 else 1 / 4
  | 1, 1, (b₁, _) => if b₁ then 1 / 4 else 3 / 4
  | 2, 0, (true, b₂) => if b₂ then 7 / 8 else 5 / 8
  | 2, 0, (false, b₂) => if b₂ then 3 / 8 else 1 / 8
  | 2, 1, (true, b₂) => if b₂ then 1 / 8 else 3 / 8
  | 2, 1, (false, b₂) => if b₂ then 5 / 8 else 7 / 8

private lemma witnessProb_measurable (m : Fin 3) (q : Fin 2) : Measurable (witnessProb m q) :=
  Measurable.of_discrete

private lemma witnessProb_nonneg (m : Fin 3) (q : Fin 2) (ω : Bool × Bool) :
    0 ≤ witnessProb m q ω := by
  fin_cases m <;> fin_cases q <;> rcases ω with ⟨b₁, b₂⟩ <;> cases b₁ <;> cases b₂ <;>
    norm_num [witnessProb]

private lemma witnessProb_le_one (m : Fin 3) (q : Fin 2) (ω : Bool × Bool) :
    witnessProb m q ω ≤ 1 := by
  fin_cases m <;> fin_cases q <;> rcases ω with ⟨b₁, b₂⟩ <;> cases b₁ <;> cases b₂ <;>
    norm_num [witnessProb]

private lemma witnessProb_sum (m : Fin 3) (ω : Bool × Bool) :
    ∑ q : Fin 2, witnessProb m q ω = 1 := by
  rw [Fin.sum_univ_two]
  fin_cases m <;> rcases ω with ⟨b₁, b₂⟩ <;> cases b₁ <;> cases b₂ <;> norm_num [witnessProb]

private lemma witnessProb_sigma_zero_eq_bot : probWindowSigma witnessProb 0 0 = ⊥ := by
  refine le_antisymm (iSup_le fun q' ↦ iSup_le fun j ↦ ?_) bot_le
  have hj0 : j.1 = 0 := Fin.le_zero_iff.mp j.2.2
  have hconst : witnessProb j.1 q' = fun _ ↦ 1 / 2 := by rw [hj0]; rfl
  rw [hconst, MeasurableSpace.comap_const]

private lemma witnessProb_sigma_one_eq_comap :
    probWindowSigma witnessProb 0 1 = MeasurableSpace.comap Prod.fst inferInstance := by
  refine le_antisymm (iSup_le fun q' ↦ iSup_le fun ⟨j, _, hj1⟩ ↦ ?_) ?_
  · fin_cases j
    · change MeasurableSpace.comap (witnessProb 0 q') inferInstance ≤ _
      have hconst : witnessProb 0 q' = fun _ ↦ 1 / 2 := rfl
      rw [hconst, MeasurableSpace.comap_const]; exact bot_le
    · change MeasurableSpace.comap (witnessProb 1 q') inferInstance ≤ _
      have hcomp : witnessProb 1 q' = (fun b : Bool ↦ witnessProb 1 q' (b, true)) ∘ Prod.fst := by
        funext ⟨b₁, b₂⟩; fin_cases q' <;> cases b₁ <;> cases b₂ <;> rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono le_top
    · exact absurd hj1 (by decide)
  · rintro s ⟨A, _, rfl⟩
    have h10 := measurable_prob_of_mem_window witnessProb (Fin.zero_le 1) le_rfl 0
    have htrue : MeasurableSet[probWindowSigma witnessProb 0 1] {ω : Bool × Bool | ω.1 = true} :=
      (show {ω : Bool × Bool | ω.1 = true} = witnessProb 1 0 ⁻¹' {3 / 4} by
        ext ⟨b₁, _⟩; cases b₁ <;> simp [witnessProb]; norm_num) ▸
        h10 (measurableSet_singleton (3 / 4))
    have hfalse : MeasurableSet[probWindowSigma witnessProb 0 1]
        {ω : Bool × Bool | ω.1 = false} :=
      (show {ω : Bool × Bool | ω.1 = false} = witnessProb 1 0 ⁻¹' {1 / 4} by
        ext ⟨b₁, _⟩; cases b₁ <;> simp [witnessProb]; norm_num) ▸
        h10 (measurableSet_singleton (1 / 4))
    by_cases htA : true ∈ A <;> by_cases hfA : false ∈ A
    · exact (show (Prod.fst : Bool × Bool → Bool) ⁻¹' A = Set.univ by
        ext ⟨b₁, _⟩; cases b₁ <;> simp [htA, hfA]).symm ▸
        (@MeasurableSet.univ (Bool × Bool) (probWindowSigma witnessProb 0 1))
    · exact (show (Prod.fst : Bool × Bool → Bool) ⁻¹' A = {ω : Bool × Bool | ω.1 = true} by
        ext ⟨b₁, _⟩; cases b₁ <;> simp [htA, hfA]).symm ▸ htrue
    · exact (show (Prod.fst : Bool × Bool → Bool) ⁻¹' A = {ω : Bool × Bool | ω.1 = false} by
        ext ⟨b₁, _⟩; cases b₁ <;> simp [htA, hfA]).symm ▸ hfalse
    · exact (show (Prod.fst : Bool × Bool → Bool) ⁻¹' A = ∅ by
        ext ⟨b₁, _⟩; cases b₁ <;> simp [htA, hfA]).symm ▸
        (@MeasurableSet.empty (Bool × Bool) (probWindowSigma witnessProb 0 1))

private lemma witness_fst_mem_iff {G : Set (Bool × Bool)}
    (hGm : MeasurableSet[probWindowSigma witnessProb 0 1] G) (b₁ : Bool) :
    (b₁, true) ∈ G ↔ (b₁, false) ∈ G := by
  rw [witnessProb_sigma_one_eq_comap] at hGm; rcases hGm with ⟨A, _, rfl⟩; rfl

private lemma witness_fst_meas_eq {α : Bool × Bool → ℝ}
    (hαm : Measurable[probWindowSigma witnessProb 0 1] α) (b₁ : Bool) :
    α (b₁, true) = α (b₁, false) :=
  (witness_fst_mem_iff (hαm (measurableSet_singleton (α (b₁, false)))) b₁).mpr rfl

private lemma witnessMeasure_condExp_one (f : Bool × Bool → ℝ) :
    witnessMeasure[f | probWindowSigma witnessProb 0 1] =ᵐ[witnessMeasure]
      fun ω ↦ (1 / 2 : ℝ) * (f (ω.1, true) + f (ω.1, false)) := by
  have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProbability
  let g : Bool × Bool → ℝ := fun ω ↦ (1 / 2 : ℝ) * (f (ω.1, true) + f (ω.1, false))
  have hgm : StronglyMeasurable[probWindowSigma witnessProb 0 1] g :=
    (show Measurable[probWindowSigma witnessProb 0 1] g from by
      rw [witnessProb_sigma_one_eq_comap]
      exact (Measurable.of_discrete :
        Measurable (fun b₁ : Bool ↦ (1 / 2 : ℝ) * (f (b₁, true) + f (b₁, false)))).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    (probWindowSigma_le_ambient witnessProb_measurable 0 1) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hgm.aestronglyMeasurable).symm
  classical
  rw [← integral_indicator MeasurableSet.of_discrete,
    ← integral_indicator MeasurableSet.of_discrete,
    witnessMeasure_integral, witnessMeasure_integral]
  have hpair : ∀ b₁ : Bool, s.indicator g (b₁, true) + s.indicator g (b₁, false) =
      s.indicator f (b₁, true) + s.indicator f (b₁, false) := fun b₁ ↦ by
    by_cases h : (b₁, true) ∈ s
    · have h' := (witness_fst_mem_iff hs b₁).mp h
      simp only [Set.indicator_of_mem h, Set.indicator_of_mem h', g]; ring
    · have h' : (b₁, false) ∉ s := fun hf ↦ h ((witness_fst_mem_iff hs b₁).mpr hf)
      simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  linarith [hpair true, hpair false]

private lemma witnessProb_integral_eq (m : Fin 3) (q : Fin 2) :
    ∫ ω, witnessProb m q ω ∂witnessMeasure = 1 / 2 := by
  rw [witnessMeasure_integral]; fin_cases m <;> fin_cases q <;> norm_num [witnessProb]

private lemma witnessProb_isWindowMartingale (q : Fin 2) :
    IsWindowMartingale witnessMeasure
      (systemWindowFiltration witnessProb witnessGrid_strictMono witnessProb_measurable)
      (discreteTime witnessGrid_strictMono 0)
      (probProcess witnessProb witnessGrid_strictMono q) := by
  have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProbability
  refine ⟨fun _ ↦ Integrable.of_finite, fun {s₁ s₂} h0s₁ hs₁s₂ ↦ ?_⟩
  rcases s₁ with ⟨_, i, rfl⟩; rcases s₂ with ⟨_, j, rfl⟩
  have hij : i ≤ j := witnessGrid_strictMono.le_iff_le.mp hs₁s₂
  have hpp : ∀ m : Fin 3, probProcess witnessProb witnessGrid_strictMono q
      (discreteTime witnessGrid_strictMono m) = witnessProb m q :=
    fun m ↦ funext fun ω ↦ probProcess_apply _ _ m q ω
  change ∀ᵐ ω ∂witnessMeasure,
    witnessMeasure[probProcess witnessProb witnessGrid_strictMono q
      (discreteTime witnessGrid_strictMono j) |
      (systemWindowFiltration witnessProb witnessGrid_strictMono witnessProb_measurable).sigma
        (discreteTime witnessGrid_strictMono 0)
        (discreteTime witnessGrid_strictMono i) h0s₁] ω =
    probProcess witnessProb witnessGrid_strictMono q (discreteTime witnessGrid_strictMono i) ω
  rw [systemWindowFiltration_sigma_eq witnessProb witnessGrid_strictMono witnessProb_measurable
    (Fin.zero_le i)]
  have hfin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  simp_rw [hpp]
  obtain rfl | hlt := eq_or_lt_of_le hij
  · rw [condExp_of_stronglyMeasurable (probWindowSigma_le_ambient witnessProb_measurable 0 i)
      (measurable_prob_of_mem_window witnessProb (Fin.zero_le i) le_rfl q).stronglyMeasurable
      Integrable.of_finite]
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hfin2] at hlt ⊢
    all_goals first
      | exact absurd hlt (by decide)
      | (rw [witnessProb_sigma_zero_eq_bot, condExp_bot, witnessProb_integral_eq]
         exact Filter.Eventually.of_forall fun _ ↦ rfl)
      | (refine (witnessMeasure_condExp_one (witnessProb 2 q)).mono fun ω hω ↦ ?_
         rw [hω]; fin_cases q <;> rcases ω with ⟨b₁, b₂⟩ <;> cases b₁ <;> cases b₂ <;>
           norm_num [witnessProb])

private lemma const_of_measurable_bot_witness {f : Bool × Bool → ℝ}
    (hf : Measurable[(⊥ : MeasurableSpace (Bool × Bool))] f) : ∃ c : ℝ, ∀ ω, f ω = c := by
  refine ⟨f (true, true), fun ω ↦ eq_of_mem_singleton ?_⟩
  rcases MeasurableSpace.measurableSet_bot_iff.mp (hf (measurableSet_singleton (f (true, true))))
    with hemp | huniv
  · exact False.elim (by
      have h : (true, true) ∈ f ⁻¹' {f (true, true)} := rfl; rw [hemp] at h; exact h)
  · exact Set.eq_univ_iff_forall.mp huniv ω

private lemma witness_univ_of_bot {G : Set (Bool × Bool)}
    (hGm : MeasurableSet[(⊥ : MeasurableSpace (Bool × Bool))] G) (hGpos : 0 < witnessMeasure G) :
    G = Set.univ := by
  rcases MeasurableSpace.measurableSet_bot_iff.mp hGm with rfl | rfl
  exacts [absurd hGpos (by simp), rfl]

private lemma witness_fst_mem_of_pos {G : Set (Bool × Bool)}
    (hGm : MeasurableSet[probWindowSigma witnessProb 0 1] G) (hGpos : 0 < witnessMeasure G) :
    ∃ b₁ : Bool, (b₁, true) ∈ G := by
  obtain ⟨⟨b₁, b₂⟩, hmem⟩ := Set.nonempty_iff_ne_empty.mpr fun (h : G = ∅) ↦ by
    rw [h, measure_empty] at hGpos; exact lt_irrefl _ hGpos
  exact ⟨b₁, by cases b₂; exacts [(witness_fst_mem_iff hGm b₁).mpr hmem, hmem]⟩

private lemma witnessProb_not_condProp :
    ∀ (k : Fin 2) (i j : Fin 2), i ≠ j →
      ∀ G : Set (Bool × Bool), MeasurableSet[probWindowSigma witnessProb 0 k.castSucc] G →
      0 < witnessMeasure G →
      ∀ (α β : Bool × Bool → ℝ), Measurable[probWindowSigma witnessProb 0 k.castSucc] α →
        Measurable[probWindowSigma witnessProb 0 k.castSucc] β →
        (∀ ω ∈ G, α ω ≠ 0 ∨ β ω ≠ 0) →
        ¬ ∀ᵐ ω ∂witnessMeasure, ω ∈ G →
          α ω * witnessProb k.succ i ω = β ω * witnessProb k.succ j ω := by
  rintro ⟨_ | _ | _, hk⟩ i j hij G hGm hGpos α β hαm hβm hnz hrel
  · rw [show probWindowSigma witnessProb 0 (⟨0, hk⟩ : Fin 2).castSucc = ⊥ from
      witnessProb_sigma_zero_eq_bot] at hGm hαm hβm
    obtain rfl := witness_univ_of_bot hGm hGpos
    obtain ⟨a, ha⟩ := const_of_measurable_bot_witness hαm
    obtain ⟨b, hb⟩ := const_of_measurable_bot_witness hβm
    have hnz' : a ≠ 0 ∨ b ≠ 0 := by simpa [ha, hb] using hnz (true, true) (Set.mem_univ _)
    have h1 := forall_of_ae_witnessMeasure hrel (true, true) (Set.mem_univ _)
    have h2 := forall_of_ae_witnessMeasure hrel (false, true) (Set.mem_univ _)
    rw [ha (true, true), hb (true, true)] at h1; rw [ha (false, true), hb (false, true)] at h2
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (norm_num [witnessProb] at h1 h2; rcases hnz' with h | h <;>
        rcases lt_or_gt_of_ne h with h | h <;> linarith)
  · change MeasurableSet[probWindowSigma witnessProb 0 1] G at hGm
    change Measurable[probWindowSigma witnessProb 0 1] α at hαm
    change Measurable[probWindowSigma witnessProb 0 1] β at hβm
    obtain ⟨b₁, hmt⟩ := witness_fst_mem_of_pos hGm hGpos
    have hmf := (witness_fst_mem_iff hGm b₁).mp hmt
    have hnz' := hnz (b₁, true) hmt
    have h1 := forall_of_ae_witnessMeasure hrel (b₁, true) hmt
    have h2 := forall_of_ae_witnessMeasure hrel (b₁, false) hmf
    rw [← witness_fst_meas_eq hαm b₁, ← witness_fst_meas_eq hβm b₁] at h2
    cases b₁ <;> fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (norm_num [witnessProb] at h1 h2; rcases hnz' with h | h <;>
        rcases lt_or_gt_of_ne h with h | h <;> linarith)
  · omega

private lemma witnessProb_not_measurable :
    ∀ (k : Fin 2) (G : Set (Bool × Bool)),
      MeasurableSet[probWindowSigma witnessProb 0 k.castSucc] G → 0 < witnessMeasure G →
      ∃ q₀ : Fin 2, ¬ ∀ᵐ ω ∂witnessMeasure, ω ∈ G →
        witnessProb k.succ q₀ ω =
          witnessMeasure[witnessProb k.succ q₀ | probWindowSigma witnessProb 0 k.castSucc] ω := by
  have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProbability
  rintro ⟨_ | _ | _, hk⟩ G hGm hGpos
  · refine ⟨0, fun hmeas ↦ ?_⟩
    rw [show probWindowSigma witnessProb 0 (⟨0, hk⟩ : Fin 2).castSucc = ⊥ from
      witnessProb_sigma_zero_eq_bot] at hGm
    obtain rfl := witness_univ_of_bot hGm hGpos
    have heq := forall_of_ae_witnessMeasure hmeas (true, true) (Set.mem_univ _)
    have hce : witnessMeasure[witnessProb 1 0 | probWindowSigma witnessProb 0 0] (true, true) =
        1 / 2 := by
      rw [witnessProb_sigma_zero_eq_bot, condExp_bot]; exact witnessProb_integral_eq 1 0
    change witnessProb 1 0 (true, true) =
      witnessMeasure[witnessProb 1 0 | probWindowSigma witnessProb 0 0] (true, true) at heq
    rw [hce] at heq; norm_num [witnessProb] at heq
  · refine ⟨0, fun hmeas ↦ ?_⟩
    change MeasurableSet[probWindowSigma witnessProb 0 1] G at hGm
    obtain ⟨b₁, hmt⟩ := witness_fst_mem_of_pos hGm hGpos
    have heq := forall_of_ae_witnessMeasure hmeas (b₁, true) hmt
    have hce := forall_of_ae_witnessMeasure (witnessMeasure_condExp_one (witnessProb 2 0))
      (b₁, true)
    change witnessProb 2 0 (b₁, true) =
      witnessMeasure[witnessProb 2 0 | probWindowSigma witnessProb 0 1] (b₁, true) at heq
    rw [hce] at heq; cases b₁ <;> norm_num [witnessProb] at heq
  · omega

/-- Positive joint-hypothesis non-vacuity witness for
`process_martingale_decoherence_and_infoGain_strict` on
$\Omega = \mathrm{Bool} \times \mathrm{Bool}$ with uniform measure assigning mass $1/4$ to each
pair, `Q = 2`, `M = 2`, $t = [0, 1, 2]$, and $\mathbb{H} = \mathbb{C}^2$: all standing hypotheses,
conditional non-proportionality (`hnot_prop`), and conditional non-measurability (`hnot_meas`) hold
simultaneously at every transition $k \in \{0, 1\}$, yielding $\nu$-a.s. strict off-diagonal
decoherence and strict Shannon–Wiener information gain at every step $k \in \{0, 1\}$. -/
theorem strict_decoherence_and_infoGain_witness :
    let ν : Measure (Bool × Bool) :=
      (1 / 4 : ℝ≥0∞) • (Measure.count : Measure (Bool × Bool))
    let t : Fin 3 → ℝ := ![0, 1, 2]
    let basis : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun q ↦ EuclideanSpace.single q (1 : ℂ)
    let phase : Fin 2 → ℝ := fun _ ↦ 0
    let prob : Fin 3 → Fin 2 → Bool × Bool → ℝ
      | 0, _, _ => 1 / 2
      | 1, 0, (b₁, _) => if b₁ then 3 / 4 else 1 / 4
      | 1, 1, (b₁, _) => if b₁ then 1 / 4 else 3 / 4
      | 2, 0, (true, b₂) => if b₂ then 7 / 8 else 5 / 8
      | 2, 0, (false, b₂) => if b₂ then 3 / 8 else 1 / 8
      | 2, 1, (true, b₂) => if b₂ then 1 / 8 else 3 / 8
      | 2, 1, (false, b₂) => if b₂ then 5 / 8 else 7 / 8
    ∃ (ht : StrictMono t) (hprob_meas : ∀ m q, Measurable (prob m q)),
      IsProbabilityMeasure ν ∧ (∀ ω : Bool × Bool, ν {ω} = 1 / 4) ∧ t 0 = 0 ∧
      Orthonormal ℂ basis ∧ (∀ m q ω, 0 ≤ prob m q ω) ∧ (∀ m q ω, prob m q ω ≤ 1) ∧
      (∀ m ω, ∑ q : Fin 2, prob m q ω = 1) ∧
      (∀ q : Fin 2, IsWindowMartingale ν
        (systemWindowFiltration prob ht hprob_meas) (discreteTime ht 0) (probProcess prob ht q)) ∧
      (∀ (k : Fin 2) (i j : Fin 2), i ≠ j → ∀ G : Set (Bool × Bool),
        MeasurableSet[probWindowSigma prob 0 k.castSucc] G → 0 < ν G →
        ∀ (α β : Bool × Bool → ℝ), Measurable[probWindowSigma prob 0 k.castSucc] α →
          Measurable[probWindowSigma prob 0 k.castSucc] β → (∀ ω ∈ G, α ω ≠ 0 ∨ β ω ≠ 0) →
          ¬ ∀ᵐ ω ∂ν, ω ∈ G → α ω * prob k.succ i ω = β ω * prob k.succ j ω) ∧
      (∀ (k : Fin 2) (G : Set (Bool × Bool)),
        MeasurableSet[probWindowSigma prob 0 k.castSucc] G → 0 < ν G →
        ∃ q₀ : Fin 2, ¬ ∀ᵐ ω ∂ν, ω ∈ G →
          prob k.succ q₀ ω = ν[prob k.succ q₀ | probWindowSigma prob 0 k.castSucc] ω) ∧
      ((∀ (k : Fin 2) (i j : Fin 2), i ≠ j → ∀ᵐ ω ∂ν,
        ‖condDensityCoord ν phase prob k i j ω‖ <
          ‖densityCoord basis phase (fun q ↦ prob k.castSucc q ω) i j‖) ∧
      (∀ k : Fin 2, ∀ᵐ ω ∂ν, shannonInfo (fun q ↦ prob k.castSucc q ω) <
        ν[fun ω' ↦ shannonInfo (fun q ↦ prob k.succ q ω') |
          probWindowSigma prob 0 k.castSucc] ω)) := by
  have hprob : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProbability
  exact ⟨witnessGrid_strictMono, witnessProb_measurable, hprob, witnessMeasure_singleton, rfl,
    witnessBasis_orthonormal, witnessProb_nonneg, witnessProb_le_one, witnessProb_sum,
    witnessProb_isWindowMartingale, witnessProb_not_condProp, witnessProb_not_measurable,
    @process_martingale_decoherence_and_infoGain_strict (Bool × Bool) (EuclideanSpace ℂ (Fin 2))
      _ witnessMeasure inferInstance _ _ 2 2 witnessGrid witnessBasis witnessBasis_orthonormal
      (fun _ ↦ 0) witnessProb witnessGrid_strictMono witnessProb_measurable witnessProb_nonneg
      witnessProb_le_one witnessProb_sum witnessProb_isWindowMartingale
      witnessProb_not_condProp witnessProb_not_measurable⟩

end NonVacuityWitness

end Papers.arxiv_2509_19491
