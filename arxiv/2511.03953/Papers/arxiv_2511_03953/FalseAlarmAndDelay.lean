module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Taposh Banerjee, Vahid Tarokh,
   "Conditional Score Learning for Quickest Change Detection in Markov Transition Kernels",
   arXiv:2511.03953 (v1), https://arxiv.org/abs/2511.03953. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03953.ChangePointModel

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENat
import TauCeti.MeasureTheory.MeasurableSpace.Option
import TauCeti.Probability.MarkovChain.Filtered.Basic

/-!
# False Alarm Lower Bound and Detection Delay Upper Bound (`arXiv:2511.03953v1`, Sections 6–7)

Formalizes the performance analysis of the truncated score-based CUSUM (SCUSUM) algorithm for
Doeblin-minorized Markov chains:
1. Lemma 6.1 (`markov_hoeffding_bound` and contiguous-block lifted-pair concentration bounds
   `pairChain_block_hoeffding_ge_le` / `pairChain_block_hoeffding_le_le`).
2. Theorem 6.2 (`mtbfa_exponential_lower_bound`): exponential lower bound on the mean time
   before false alarm $\mathbb{E}_\infty[T(b)] \ge \frac{2\sqrt{2}}{3}
   \exp(\frac{4\delta(b-\mu)}{\mu^2})$ for $b > \mu$.
3. Theorem 7.1 (`detection_delay_nonasymptotic_upper_bound` and
   `detection_delay_asymptotic_upper_bound`): non-asymptotic and asymptotic upper bounds on
   the expected detection delay $\mathbb{E}_1[T(b)] \le 1 + n_0(1 + o(1))$ as $b \to \infty$.

## Main declarations

* `markov_hoeffding_bound`: Lemma 6.1 (`\label{lem:Hoeffding}`).
* `pairChain_block_hoeffding_ge_le`, `pairChain_block_hoeffding_le_le`: upper- and lower-tail
  Glynn–Ormoneit concentration inequalities on arbitrary contiguous blocks of the consecutive-pair
  chain $B_t = (X_t, X_{t+1})$.
* `quadratic_lower_bound_eq31`, `floor_opt_quadratic_sum_bound`: algebraic inequalities in the
  false-alarm proof (`Eq. (26)` and the unnumbered `align*` display following `Eq. (27)`).
* `mtbfa_exponential_lower_bound`: Theorem 6.2 (`\label{thm:false_alarm_lower_bound}`,
  following `Eq. (22)`).
* `detection_delay_nonasymptotic_upper_bound`, `detection_delay_asymptotic_upper_bound`:
  Theorem 7.1 (`\label{thm:Delay_upper_bound}`, following `Eq. (34)`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.03953v1`), Sections 6–7:
* `\label{lem:Hoeffding}`: `markov_hoeffding_bound`.
* `\label{thm:false_alarm_lower_bound}` (`Eqs. (22)–(27)` and unnumbered displays):
  `mtbfa_exponential_lower_bound`.
* `\label{thm:Delay_upper_bound}` (`Eqs. (28)–(34)` and unnumbered displays):
  `detection_delay_nonasymptotic_upper_bound`, `detection_delay_asymptotic_upper_bound`.

## Formalization notes

* In Theorem 6.2 (`main.tex` L614–625), $L^* = \frac{-1 + \sqrt{1 + 8A}}{2}$ is real-valued,
  whereas the finite sum in `Eq. (27)` and the unnumbered `align*` display following it
  ranges over integers $N = 1, \dots, L$. Taking the integer floor $L = \lfloor L^* \rfloor \ge 1$
  preserves the exact constant $\frac{2\sqrt{2}}{3}$ for all $b > \mu$
  (`floor_opt_quadratic_sum_bound`).
* In Theorem 7.1 (`main.tex` L637), $I \triangleq \mathbb{E}_1[\varphi(s(B_t))] < \infty$ is
  stated without writing $0 < I$ explicitly, while `Eqs. (30)–(31)` and $n_0 = \lfloor (b +
  \mu)/I \rfloor$
  require $b - n I < 0$ for $n \ge n_0 + 1$ and $I > 0$. We state `0 < I` explicitly (`hI : 0 < I`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_03953

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Lemma 6.1 and Contiguous-Block Concentration for Lifted Pair Chains -/

section LiftedConcentration

variable {E : Type*} [MeasurableSpace E]

/-- **Lemma 6.1** (`\label{lem:Hoeffding}`): Glynn–Ormoneit Hoeffding inequality for a
Doeblin-minorized Markov chain. -/
theorem markov_hoeffding_bound (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ] {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (κ ^ l) lam phi) (hl : 0 < l) (hlam0 : 0 < lam)
    {f : E → ℝ} {M : ℝ} (hM : 0 < M) (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (n : ℕ) {ε : ℝ}
    (hn : 2 * ((l : ℝ) + 1) * M / lam < (n : ℝ) * ε) :
    let μ_f := 2 * ((l : ℝ) + 1) * M / lam
    (markovChainLaw ν κ).real {ω | (n : ℝ) * ε ≤ |(∑ t ∈ Finset.Icc 1 n, f (ω t)) -
        ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (ω' t)) ∂(markovChainLaw ν κ)|} ≤
      2 * Real.exp (-2 * ((n : ℝ) * ε - μ_f) ^ 2 / ((n : ℝ) * μ_f ^ 2)) :=
  κ.glynnOrmoneit_hoeffding_abs_ge_le ν hD hl hlam0 hM hf hf_bdd n hn

private def optionPadKernel (μ₀ : Measure E) (κ : Kernel E E) :
    Kernel (Option E) (Option E) where
  toFun o := match o with
    | none => μ₀.map some
    | some p => (κ p).map some
  measurable' :=
    Option.measurable_iff.mpr
      ((Measure.measurable_map some Option.measurable_some).comp κ.measurable)

private instance instIsMarkovKernelOptionPadKernel (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    (κ : Kernel E E) [IsMarkovKernel κ] :
    IsMarkovKernel (optionPadKernel μ₀ κ) where
  isProbabilityMeasure o := by
    cases o with
    | none =>
      change IsProbabilityMeasure (μ₀.map some)
      exact ⟨by rw [Measure.map_apply Option.measurable_some MeasurableSet.univ]; simp⟩
    | some p =>
      change IsProbabilityMeasure ((κ p).map some)
      exact ⟨by rw [Measure.map_apply Option.measurable_some MeasurableSet.univ]; simp⟩

private lemma optionPadKernel_pow_succ_some (μ₀ : Measure E)
    (κ : Kernel E E) (m : ℕ) (p : E) :
    (optionPadKernel μ₀ κ ^ (m + 1)) (some p) = ((κ ^ (m + 1)) p).map some := by
  induction m generalizing p with
  | zero =>
    rw [zero_add, pow_one, pow_one]
    rfl
  | succ m ih =>
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply]
    have h1 : optionPadKernel μ₀ κ (some p) = (κ p).map some := rfl
    rw [h1, Measure.bind_map Option.measurable_some.aemeasurable
      (optionPadKernel μ₀ κ ^ (m + 1)).aemeasurable]
    simp_rw [ih]
    rw [← Measure.map_bind (κ ^ (m + 1)).aemeasurable Option.measurable_some.aemeasurable]
    congr 1

private lemma optionPadKernel_pow_succ_none (μ₀ : Measure E)
    (κ : Kernel E E) (m : ℕ) :
    (optionPadKernel μ₀ κ ^ (m + 1)) none = ((κ ^ m) ∘ₘ μ₀).map some := by
  rw [Kernel.pow_add, pow_one, Kernel.comp_apply]
  have h1 : optionPadKernel μ₀ κ none = μ₀.map some := rfl
  rw [h1, Measure.bind_map Option.measurable_some.aemeasurable
    (optionPadKernel μ₀ κ ^ m).aemeasurable]
  cases m with
  | zero =>
    simp only [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.id_comp]
    ext S hS
    have hmeas : Measurable (fun a : E ↦ Measure.dirac (some a)) :=
      Measure.measurable_dirac.comp Option.measurable_some
    rw [Measure.bind_apply hS hmeas.aemeasurable,
      Measure.map_apply Option.measurable_some hS]
    simp_rw [Measure.dirac_apply' _ hS]
    have hind : (fun a : E ↦ S.indicator (1 : Option E → ℝ≥0∞) (some a)) =
        (some ⁻¹' S).indicator 1 := by
      ext a
      rfl
    rw [hind, lintegral_indicator (Option.measurable_some hS)]
    simp
  | succ k =>
    simp_rw [optionPadKernel_pow_succ_some]
    rw [← Measure.map_bind (κ ^ (k + 1)).aemeasurable Option.measurable_some.aemeasurable]

private lemma pairLiftKernel_pow_comp_compProd (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (κ : Kernel E E) [IsMarkovKernel κ] (m : ℕ) :
    (κ.pairLiftKernel ^ m) ∘ₘ (π₀ ⊗ₘ κ) = ((κ ^ m) ∘ₘ π₀) ⊗ₘ κ := by
  cases m with
  | zero =>
    rw [pow_zero, pow_zero, Kernel.one_def, Kernel.one_def, Measure.id_comp, Measure.id_comp]
  | succ m =>
    ext S hS
    rw [Measure.bind_apply hS (κ.pairLiftKernel ^ (m + 1)).aemeasurable]
    simp_rw [Kernel.pairLiftKernel_pow_succ_apply, Measure.compProd_apply hS]
    let g : E → ℝ≥0∞ := fun z ↦ ∫⁻ y, (κ y) (Prod.mk y ⁻¹' S) ∂(κ ^ m) z
    have hg : Measurable g :=
      (Kernel.measurable_kernel_prodMk_left hS).lintegral_kernel
    have hprod : (∫⁻ p : E × E, g p.2 ∂(π₀ ⊗ₘ κ)) = ∫⁻ x, ∫⁻ z, g z ∂κ x ∂π₀ :=
      Measure.lintegral_compProd (hg.comp measurable_snd)
    change (∫⁻ p : E × E, g p.2 ∂(π₀ ⊗ₘ κ)) =
      ∫⁻ y, (κ y) (Prod.mk y ⁻¹' S) ∂((κ ^ (m + 1)) ∘ₘ π₀)
    rw [hprod]
    simp_rw [← Measure.lintegral_bind κ.aemeasurable hg.aemeasurable]
    dsimp only [g]
    have hpow : (fun a ↦ ⇑(κ ^ m) ∘ₘ κ a) = ⇑(κ ^ (m + 1)) :=
      funext fun a ↦ by rw [Kernel.pow_add, pow_one, Kernel.comp_apply]
    rw [← Measure.lintegral_bind (κ ^ m).aemeasurable
      (Kernel.measurable_kernel_prodMk_left hS).aemeasurable,
      Measure.bind_bind κ.aemeasurable (κ ^ m).aemeasurable,
      hpow]

private lemma doeblin_comp_le {κ : Kernel E E} {l : ℕ} {lam : ℝ} {phi : Measure E}
    (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hmin : ∀ x ⦃B : Set E⦄, MeasurableSet B → ENNReal.ofReal lam * phi B ≤ ((κ ^ l) x) B)
    (B : Set E) (hB : MeasurableSet B) :
    (ENNReal.ofReal lam • phi) B ≤ ((κ ^ l) ∘ₘ π₀) B := by
  rw [smul_apply, smul_eq_mul, Measure.bind_apply hB (κ ^ l).aemeasurable]
  calc ENNReal.ofReal lam * phi B
      = ∫⁻ _x, ENNReal.ofReal lam * phi B ∂π₀ := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ x, ((κ ^ l) x) B ∂π₀ :=
        lintegral_mono fun x ↦ hmin x hB

private lemma optionPadKernel_pairLift_isDoeblinMinorized (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (κ : Kernel E E) [IsMarkovKernel κ] {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (κ ^ l) lam phi) :
    IsDoeblinMinorized (optionPadKernel (π₀ ⊗ₘ κ) κ.pairLiftKernel ^ (l + 1)) lam
      ((phi ⊗ₘ κ).map some) := by
  have hD_pair : IsDoeblinMinorized (κ.pairLiftKernel ^ (l + 1)) lam (phi ⊗ₘ κ) :=
    hD.pairLiftKernel
  rw [isDoeblinMinorized_iff] at hD hD_pair ⊢
  obtain ⟨hlam, hphi, hmin⟩ := hD
  obtain ⟨_, hphi_pair, hmin_pair⟩ := hD_pair
  have hprob_some : IsProbabilityMeasure ((phi ⊗ₘ κ).map some) :=
    ⟨by rw [Measure.map_apply Option.measurable_some MeasurableSet.univ]; simp⟩
  refine ⟨hlam, hprob_some, fun o S hS ↦ ?_⟩
  cases o with
  | none =>
    rw [optionPadKernel_pow_succ_none, Measure.map_apply Option.measurable_some hS,
      Measure.map_apply Option.measurable_some hS, pairLiftKernel_pow_comp_compProd,
      Measure.compProd_apply (Option.measurable_some hS),
      Measure.compProd_apply (Option.measurable_some hS),
      ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono'
      (Measure.le_iff.mpr fun B hB ↦ doeblin_comp_le π₀ hmin B hB) (fun _ ↦ le_rfl)
  | some p =>
    rw [optionPadKernel_pow_succ_some, Measure.map_apply Option.measurable_some hS,
      Measure.map_apply Option.measurable_some hS]
    exact hmin_pair p (Option.measurable_some hS)

private def optionPadFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq n := match n with
    | 0 => ⊥
    | k + 1 => ℱ k
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ℱ.mono (by omega)
  le' n := by
    cases n with
    | zero => exact bot_le
    | succ k => exact ℱ.le k

private def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (k : ℕ) : Filtration ℕ mΩ where
  seq j := ℱ (k + j)
  mono' i j hij := ℱ.mono (by omega)
  le' j := ℱ.le (k + j)

private def optionPadProcess {Ω α : Type*} (Y : ℕ → Ω → α) (n : ℕ) (ω : Ω) : Option α :=
  match n with
  | 0 => none
  | k + 1 => some (Y k ω)

private lemma isMarkovChain_optionPadProcess {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → α}
    {κ : Kernel α α} [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hMC : IsMarkovChain ℱ Y κ P) :
    IsMarkovChain (optionPadFiltration ℱ) (optionPadProcess Y)
      (optionPadKernel (P.map (Y 0)) κ) P where
  adapted n := by
    cases n with
    | zero => exact measurable_const
    | succ k => exact Option.measurable_some.comp (hMC.adapted k)
  condExp_eq n g hg hb := by
    obtain ⟨C, hC⟩ := hb
    cases n with
    | zero =>
      have h0 : optionPadFiltration ℱ 0 = ⊥ := rfl
      have hY0 : Measurable (Y 0) := (hMC.adapted 0).mono (ℱ.le 0) le_rfl
      rw [h0, condExp_bot]
      refine Filter.EventuallyEq.of_eq ?_
      funext ω
      change ∫ ω', g (some (Y 0 ω')) ∂P = ∫ z, g z ∂((P.map (Y 0)).map some)
      rw [Measure.map_map Option.measurable_some hY0,
        integral_map (Option.measurable_some.comp hY0).aemeasurable hg.aestronglyMeasurable]
      rfl
    | succ k =>
      have hcomp_meas : Measurable (g ∘ some) := hg.comp Option.measurable_some
      have hcomp_bdd : ∃ C', ∀ y, ‖(g ∘ some) y‖ ≤ C' := ⟨C, fun y ↦ hC (some y)⟩
      filter_upwards [hMC.condExp_eq k (g ∘ some) hcomp_meas hcomp_bdd] with ω hω
      change P[fun ω' ↦ (g ∘ some) (Y (k + 1) ω') | ℱ k] ω =
        ∫ z, g z ∂((κ (Y k ω)).map some)
      rw [hω, integral_map Option.measurable_some.aemeasurable hg.aestronglyMeasurable]
      rfl

private lemma isMarkovChain_shift {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → α}
    {κ : Kernel α α} [IsMarkovKernel κ] {P : Measure Ω}
    (hMC : IsMarkovChain ℱ Y κ P) (k : ℕ) :
    IsMarkovChain (shiftFiltration ℱ k) (fun j ω ↦ Y (k + j) ω) κ P where
  adapted j := hMC.adapted (k + j)
  condExp_eq j g hg hb := by
    have hadd : k + (j + 1) = (k + j) + 1 := by omega
    change P[fun ω ↦ g (Y (k + (j + 1)) ω) | ℱ (k + j)] =ᵐ[P]
      fun ω ↦ ∫ y, g y ∂κ (Y (k + j) ω)
    rw [hadd]
    exact hMC.condExp_eq (k + j) g hg hb

/-- **Upper-tail Glynn–Ormoneit Hoeffding inequality on arbitrary contiguous blocks**
`Finset.Ico k (k + m)` (`k ≥ 0`, `m ≥ 1`) of the consecutive-pair process `B_j = (X_j, X_{j+1})`
under `noChangeLaw P π₀`. -/
theorem pairChain_block_hoeffding_ge_le (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (P : Kernel E E) [IsMarkovKernel P] {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (P ^ l) lam phi) (hlam0 : 0 < lam)
    {f : E × E → ℝ} {M : ℝ} (hM : 0 < M) (hf : Measurable f) (hf_bdd : ∀ p, |f p| ≤ M)
    (k m : ℕ) {ε : ℝ}
    (hm : 2 * (((l + 1 : ℕ) : ℝ) + 1) * M / lam < (m : ℝ) * ε) :
    let μ := 2 * (((l + 1 : ℕ) : ℝ) + 1) * M / lam
    (noChangeLaw P π₀).real
      {ω | (m : ℝ) * ε ≤ (∑ j ∈ Finset.Ico k (k + m), f (pairProcessOfPath ω j)) -
        ∫ ω', (∑ j ∈ Finset.Ico k (k + m), f (pairProcessOfPath ω' j))
          ∂(noChangeLaw P π₀)} ≤
      Real.exp (-2 * ((m : ℝ) * ε - μ) ^ 2 / ((m : ℝ) * μ ^ 2)) := by
  intro μ
  let ν_pair : Measure (E × E) := π₀ ⊗ₘ P
  have hν_prob : IsProbabilityMeasure ν_pair := inferInstance
  let Q_pair : Measure (ℕ → E × E) := markovChainLaw ν_pair P.pairLiftKernel
  have hlaw : HasLaw pairProcessOfPath Q_pair (noChangeLaw P π₀) :=
    hasLaw_pairProcessOfPath π₀ P
  let Y : ℕ → (ℕ → E × E) → E × E := fun j η ↦ η j
  have hMC_Y : IsMarkovChain Filtration.piLE Y P.pairLiftKernel Q_pair :=
    isMarkovChain_markovChainLaw ν_pair P.pairLiftKernel
  have hmap0 : Q_pair.map (Y 0) = ν_pair := markovChainLaw_map_eval_zero ν_pair P.pairLiftKernel
  let κ_pad := optionPadKernel (Q_pair.map (Y 0)) P.pairLiftKernel
  have hMC_pad : IsMarkovChain (shiftFiltration (optionPadFiltration Filtration.piLE) k)
      (fun j η ↦ optionPadProcess Y (k + j) η) κ_pad Q_pair :=
    isMarkovChain_shift (isMarkovChain_optionPadProcess hMC_Y) k
  have hD_pad : IsDoeblinMinorized (κ_pad ^ (l + 1)) lam ((phi ⊗ₘ P).map some) := by
    dsimp only [κ_pad]
    rw [hmap0]
    exact optionPadKernel_pairLift_isDoeblinMinorized π₀ P hD
  let f_opt : Option (E × E) → ℝ := fun o ↦ o.elim 0 f
  have hf_opt_meas : Measurable f_opt := Option.measurable_elim 0 hf
  have hf_opt_bdd : ∀ o, |f_opt o| ≤ M := fun o ↦ by
    cases o with
    | none => simp [f_opt, hM.le]
    | some p => exact hf_bdd p
  have hsum_eq (η : ℕ → E × E) :
      (∑ t ∈ Finset.Icc 1 m, f_opt (optionPadProcess Y (k + t) η)) =
      ∑ j ∈ Finset.Ico k (k + m), f (η j) := by
    refine Finset.sum_nbij' (fun t ↦ k + t - 1) (fun j ↦ j - k + 1)
      (fun t ht ↦ ?_) (fun j hj ↦ ?_) (fun t ht ↦ ?_) (fun j hj ↦ ?_) (fun t ht ↦ ?_)
    · rw [Finset.mem_Icc] at ht; rw [Finset.mem_Ico]; omega
    · rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at ht; omega
    · rw [Finset.mem_Ico] at hj; omega
    · rw [Finset.mem_Icc] at ht
      have hk : k + t = (k + t - 1) + 1 := by omega
      rw [hk]
      rfl
  have hhoeff := IsMarkovChain.glynnOrmoneit_hoeffding_ge_le hMC_pad hD_pad
    (Nat.succ_pos l) hlam0 hM hf_opt_meas hf_opt_bdd m hm
  simp_rw [hsum_eq] at hhoeff
  have hsum_meas : Measurable (fun η : ℕ → E × E ↦ ∑ j ∈ Finset.Ico k (k + m), f (η j)) :=
    Finset.measurable_sum _ fun j _ ↦ hf.comp (measurable_pi_apply j)
  have hint_map :
      (∫ ω', (∑ j ∈ Finset.Ico k (k + m), f (pairProcessOfPath ω' j)) ∂(noChangeLaw P π₀)) =
      ∫ η, (∑ j ∈ Finset.Ico k (k + m), f (η j)) ∂Q_pair := by
    rw [← hlaw.map_eq,
      integral_map measurable_pairProcessOfPath.aemeasurable hsum_meas.aestronglyMeasurable]
  have hset_meas : MeasurableSet
      {η : ℕ → E × E | (m : ℝ) * ε ≤ (∑ j ∈ Finset.Ico k (k + m), f (η j)) -
        ∫ η', (∑ j ∈ Finset.Ico k (k + m), f (η' j)) ∂Q_pair} :=
    measurableSet_le measurable_const (hsum_meas.sub measurable_const)
  have hmeas_eq :
      (noChangeLaw P π₀).real
        {ω | (m : ℝ) * ε ≤ (∑ j ∈ Finset.Ico k (k + m), f (pairProcessOfPath ω j)) -
          ∫ ω', (∑ j ∈ Finset.Ico k (k + m), f (pairProcessOfPath ω' j))
            ∂(noChangeLaw P π₀)} =
      Q_pair.real
        {η | (m : ℝ) * ε ≤ (∑ j ∈ Finset.Ico k (k + m), f (η j)) -
          ∫ η', (∑ j ∈ Finset.Ico k (k + m), f (η' j)) ∂Q_pair} := by
    rw [hint_map]
    have hmap_apply :
        (noChangeLaw P π₀)
          {ω | (m : ℝ) * ε ≤ (∑ j ∈ Finset.Ico k (k + m), f (pairProcessOfPath ω j)) -
            ∫ η, (∑ j ∈ Finset.Ico k (k + m), f (η j)) ∂Q_pair} =
        (Measure.map pairProcessOfPath (noChangeLaw P π₀))
          {η | (m : ℝ) * ε ≤ (∑ j ∈ Finset.Ico k (k + m), f (η j)) -
            ∫ η', (∑ j ∈ Finset.Ico k (k + m), f (η' j)) ∂Q_pair} :=
      (Measure.map_apply measurable_pairProcessOfPath hset_meas).symm
    simp only [Measure.real, hmap_apply, hlaw.map_eq]
  rw [hmeas_eq]
  exact hhoeff

/-- **Lower-tail Glynn–Ormoneit Hoeffding inequality on arbitrary contiguous blocks**
`Finset.Ico k (k + m)` (`k ≥ 0`, `m ≥ 1`) of the consecutive-pair process `B_j = (X_j, X_{j+1})`. -/
theorem pairChain_block_hoeffding_le_le (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (P : Kernel E E) [IsMarkovKernel P] {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (P ^ l) lam phi) (hlam0 : 0 < lam)
    {f : E × E → ℝ} {M : ℝ} (hM : 0 < M) (hf : Measurable f) (hf_bdd : ∀ p, |f p| ≤ M)
    (k m : ℕ) {ε : ℝ}
    (hm : 2 * (((l + 1 : ℕ) : ℝ) + 1) * M / lam < (m : ℝ) * ε) :
    let μ := 2 * (((l + 1 : ℕ) : ℝ) + 1) * M / lam
    (noChangeLaw P π₀).real
      {ω | (∑ j ∈ Finset.Ico k (k + m), f (pairProcessOfPath ω j)) -
        ∫ ω', (∑ j ∈ Finset.Ico k (k + m), f (pairProcessOfPath ω' j))
          ∂(noChangeLaw P π₀) ≤ -((m : ℝ) * ε)} ≤
      Real.exp (-2 * ((m : ℝ) * ε - μ) ^ 2 / ((m : ℝ) * μ ^ 2)) := by
  have hneg := pairChain_block_hoeffding_ge_le π₀ P hD hlam0 hM hf.neg
    (fun p ↦ by simpa using hf_bdd p) k m hm
  have hset :
      {ω | (∑ j ∈ Finset.Ico k (k + m), f (pairProcessOfPath ω j)) -
        ∫ ω', (∑ j ∈ Finset.Ico k (k + m), f (pairProcessOfPath ω' j))
          ∂(noChangeLaw P π₀) ≤ -((m : ℝ) * ε)} =
      {ω | (m : ℝ) * ε ≤ (∑ j ∈ Finset.Ico k (k + m), (-f) (pairProcessOfPath ω j)) -
        ∫ ω', (∑ j ∈ Finset.Ico k (k + m), (-f) (pairProcessOfPath ω' j))
          ∂(noChangeLaw P π₀)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib, integral_neg]
    constructor <;> intro h <;> linarith
  simpa only [hset] using hneg

end LiftedConcentration

/-! ### 2. Theorem 6.2: Exponential Lower Bound on Mean Time Before False Alarm -/

section FalseAlarmLowerBound

/-- **Quadratic lower bound** (`Eq. (26)`): for all $m \ge 1$, $\delta \in \mathbb{R}$, $\mu > 0$,
and $b \in \mathbb{R}$,
$$\frac{(b - \mu + m\delta)^2}{m \mu^2} \ge \frac{4(b - \mu)\delta}{\mu^2}.$$ -/
theorem quadratic_lower_bound_eq31 (b μ δ : ℝ) (hμ : 0 < μ) {m : ℕ} (hm : 1 ≤ m) :
    4 * (b - μ) * δ / μ ^ 2 ≤ (b - μ + (m : ℝ) * δ) ^ 2 / ((m : ℝ) * μ ^ 2) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (m : ℝ) * μ ^ 2 := by positivity
  rw [div_le_div_iff₀ (sq_pos_of_pos hμ) hden_pos]
  have hsq : 0 ≤ ((b - μ) - (m : ℝ) * δ) ^ 2 := sq_nonneg _
  nlinarith [sq_pos_of_pos hμ]

/-- **Integer-floor quadratic optimization bound** (Theorem 6.2 proof, unnumbered `align*`
display following `Eq. (27)`): for any real $A > 1$,
setting $L = \lfloor \frac{-1 + \sqrt{1 + 8A}}{2} \rfloor \ge 1$,
$$1 + \sum_{N=1}^L \left(1 - \frac{N(N+1)}{2A}\right) \ge \frac{2\sqrt{2}}{3} \sqrt{A}.$$ -/
theorem floor_opt_quadratic_sum_bound {A : ℝ} (hA : 1 < A) :
    let L : ℕ := ⌊(-1 + Real.sqrt (1 + 8 * A)) / 2⌋₊
    1 ≤ L ∧
    (2 * Real.sqrt 2 / 3) * Real.sqrt A ≤
      1 + ∑ N ∈ Finset.Icc 1 L, (1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A)) := by
  intro L
  have hdisc_pos : 0 < 1 + 8 * A := by linarith
  have hsqrt_gt_3 : 3 < Real.sqrt (1 + 8 * A) := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hLstar_ge_1 : (1 : ℝ) ≤ (-1 + Real.sqrt (1 + 8 * A)) / 2 := by linarith
  have hL_ge_1 : 1 ≤ L := Nat.le_floor (by exact_mod_cast hLstar_ge_1)
  refine ⟨hL_ge_1, ?_⟩
  have hL_le : (L : ℝ) ≤ (-1 + Real.sqrt (1 + 8 * A)) / 2 :=
    Nat.floor_le (by linarith)
  have hL_gt : (-1 + Real.sqrt (1 + 8 * A)) / 2 < (L : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlow : (L : ℝ) * ((L : ℝ) + 1) ≤ 2 * A := by
    have h1 : 2 * (L : ℝ) + 1 ≤ Real.sqrt (1 + 8 * A) := by linarith
    have h2 : (2 * (L : ℝ) + 1) ^ 2 ≤ 1 + 8 * A := by
      calc (2 * (L : ℝ) + 1) ^ 2 ≤ Real.sqrt (1 + 8 * A) ^ 2 := by nlinarith
        _ = 1 + 8 * A := Real.sq_sqrt hdisc_pos.le
    linarith
  have hhigh : 2 * A < ((L : ℝ) + 1) * ((L : ℝ) + 2) := by
    have h1 : Real.sqrt (1 + 8 * A) < 2 * (L : ℝ) + 3 := by linarith
    have h2 : 1 + 8 * A < (2 * (L : ℝ) + 3) ^ 2 := by
      calc 1 + 8 * A = Real.sqrt (1 + 8 * A) ^ 2 := (Real.sq_sqrt hdisc_pos.le).symm
        _ < (2 * (L : ℝ) + 3) ^ 2 := by nlinarith [Real.sqrt_nonneg (1 + 8 * A)]
    linarith
  have hsum_id :
      1 + ∑ N ∈ Finset.Icc 1 L, (1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A)) =
      1 + (L : ℝ) - (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * A) := by
    have hind : ∀ n : ℕ,
        (∑ N ∈ Finset.Icc 1 n, (1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A))) =
        (n : ℝ) - (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / (6 * A) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
        push_cast
        field_simp [show A ≠ 0 by linarith]
        ring
    rw [hind L]
    ring
  rw [hsum_id]
  let u : ℝ := Real.sqrt A
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = A := Real.sq_sqrt (by linarith)
  let u₁ : ℝ := Real.sqrt ((L : ℝ) * ((L : ℝ) + 1) / 2)
  let u₂ : ℝ := Real.sqrt (((L : ℝ) + 1) * ((L : ℝ) + 2) / 2)
  have hL_pos : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu₁_pos : 0 < u₁ := Real.sqrt_pos.mpr (by positivity)
  have hu₂_pos : 0 < u₂ := Real.sqrt_pos.mpr (by positivity)
  have hu₁_sq : u₁ ^ 2 = (L : ℝ) * ((L : ℝ) + 1) / 2 := Real.sq_sqrt (by positivity)
  have hu₂_sq : u₂ ^ 2 = ((L : ℝ) + 1) * ((L : ℝ) + 2) / 2 := Real.sq_sqrt (by positivity)
  have hu₁_le : u₁ ≤ u := by
    rw [← Real.sqrt_sq hu_pos.le]
    exact Real.sqrt_le_sqrt (by linarith [hu_sq])
  have hu_le₂ : u ≤ u₂ := by
    rw [← Real.sqrt_sq hu_pos.le]
    exact Real.sqrt_le_sqrt (by linarith [hu_sq])
  have hu₁_lt_u₂ : u₁ < u₂ := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith
  have hconvex : 1 / u ^ 2 ≤ ((u₂ - u) / (u₂ - u₁)) * (1 / u₁ ^ 2) +
      ((u - u₁) / (u₂ - u₁)) * (1 / u₂ ^ 2) := by
    have hdiff : ((u₂ - u) / (u₂ - u₁)) * (1 / u₁ ^ 2) +
        ((u - u₁) / (u₂ - u₁)) * (1 / u₂ ^ 2) - 1 / u ^ 2 =
        (u - u₁) * (u₂ - u) * (u₁ * u₂ + u * (u₁ + u₂)) / (u ^ 2 * u₁ ^ 2 * u₂ ^ 2) := by
      field_simp [ne_of_gt (sub_pos.mpr hu₁_lt_u₂), ne_of_gt hu_pos,
        ne_of_gt hu₁_pos, ne_of_gt hu₂_pos]
      ring
    have hnonneg : 0 ≤ (u - u₁) * (u₂ - u) * (u₁ * u₂ + u * (u₁ + u₂)) /
        (u ^ 2 * u₁ ^ 2 * u₂ ^ 2) := by
      have hnum : 0 ≤ (u - u₁) * (u₂ - u) * (u₁ * u₂ + u * (u₁ + u₂)) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hu₁_le) (sub_nonneg.mpr hu_le₂)) (by positivity)
      exact div_nonneg hnum (by positivity)
    linarith
  have h_end₁ : (2 * Real.sqrt 2 / 3) * u₁ ≤
      1 + (L : ℝ) - (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₁ ^ 2) := by
    have hterm : (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₁ ^ 2) =
        ((L : ℝ) + 2) / 3 := by
      rw [hu₁_sq]; field_simp [ne_of_gt hL_pos]; ring
    have hsqrt_prod : Real.sqrt 2 * u₁ = Real.sqrt ((L : ℝ) * ((L : ℝ) + 1)) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    have hsq_cmp : (2 * Real.sqrt ((L : ℝ) * ((L : ℝ) + 1))) ^ 2 ≤ (2 * (L : ℝ) + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hlin : 2 * Real.sqrt ((L : ℝ) * ((L : ℝ) + 1)) ≤ 2 * (L : ℝ) + 1 := by
      nlinarith [Real.sqrt_nonneg ((L : ℝ) * ((L : ℝ) + 1))]
    rw [hterm]
    linarith [show (2 * Real.sqrt 2 / 3) * u₁ = 2 * (Real.sqrt 2 * u₁) / 3 by ring]
  have h_end₂ : (2 * Real.sqrt 2 / 3) * u₂ ≤
      1 + (L : ℝ) - (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₂ ^ 2) := by
    have hterm : (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₂ ^ 2) =
        (L : ℝ) / 3 := by
      rw [hu₂_sq]; field_simp [show (L : ℝ) + 1 ≠ 0 by linarith, show (L : ℝ) + 2 ≠ 0 by linarith]
      ring
    have hsqrt_prod : Real.sqrt 2 * u₂ = Real.sqrt (((L : ℝ) + 1) * ((L : ℝ) + 2)) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    have hsq_cmp : (2 * Real.sqrt (((L : ℝ) + 1) * ((L : ℝ) + 2))) ^ 2 ≤
        (2 * (L : ℝ) + 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hlin : 2 * Real.sqrt (((L : ℝ) + 1) * ((L : ℝ) + 2)) ≤ 2 * (L : ℝ) + 3 := by
      nlinarith [Real.sqrt_nonneg (((L : ℝ) + 1) * ((L : ℝ) + 2))]
    rw [hterm]
    linarith [show (2 * Real.sqrt 2 / 3) * u₂ = 2 * (Real.sqrt 2 * u₂) / 3 by ring]
  let w₁ : ℝ := (u₂ - u) / (u₂ - u₁)
  let w₂ : ℝ := (u - u₁) / (u₂ - u₁)
  have hw₁_nonneg : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr hu_le₂) (sub_pos.mpr hu₁_lt_u₂).le
  have hw₂_nonneg : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr hu₁_le) (sub_pos.mpr hu₁_lt_u₂).le
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    rw [← add_div, sub_add_sub_cancel, div_self (ne_of_gt (sub_pos.mpr hu₁_lt_u₂))]
  have hu_comb : u = w₁ * u₁ + w₂ * u₂ := by
    dsimp only [w₁, w₂]
    field_simp [ne_of_gt (sub_pos.mpr hu₁_lt_u₂)]
    ring
  have hK_nonneg : 0 ≤ (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / 6 := by positivity
  have hA_eq : (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * A) =
      ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / 6) * (1 / u ^ 2) := by
    rw [← hu_sq]; ring
  rw [hA_eq]
  have hcomb_bound :
      ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / 6) * (1 / u ^ 2) ≤
      w₁ * ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₁ ^ 2)) +
      w₂ * ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₂ ^ 2)) := by
    calc ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / 6) * (1 / u ^ 2)
        ≤ ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / 6) *
            (w₁ * (1 / u₁ ^ 2) + w₂ * (1 / u₂ ^ 2)) :=
          mul_le_mul_of_nonneg_left hconvex hK_nonneg
      _ = w₁ * ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₁ ^ 2)) +
          w₂ * ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₂ ^ 2)) := by ring
  calc (2 * Real.sqrt 2 / 3) * u
      = w₁ * ((2 * Real.sqrt 2 / 3) * u₁) + w₂ * ((2 * Real.sqrt 2 / 3) * u₂) := by
        rw [hu_comb]; ring
    _ ≤ w₁ * (1 + (L : ℝ) - (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₁ ^ 2)) +
        w₂ * (1 + (L : ℝ) - (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₂ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left h_end₁ hw₁_nonneg)
          (mul_le_mul_of_nonneg_left h_end₂ hw₂_nonneg)
    _ = (w₁ + w₂) * (1 + (L : ℝ)) -
        (w₁ * ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₁ ^ 2)) +
         w₂ * ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₂ ^ 2))) := by ring
    _ = 1 + (L : ℝ) -
        (w₁ * ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₁ ^ 2)) +
         w₂ * ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / (6 * u₂ ^ 2))) := by
        rw [hw_sum, one_mul]
    _ ≤ 1 + (L : ℝ) - ((L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / 6) * (1 / u ^ 2) := by
        linarith

private lemma lintegral_enat_eq_tsum_meas_gt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {T : Ω → ℕ∞} (hT : Measurable T) :
    ∫⁻ ω, ENat.toENNReal (T ω) ∂P = ∑' N : ℕ, P {ω | (N : ℕ∞) < T ω} := by
  have hpoint : ∀ ω, ENat.toENNReal (T ω) =
      ∑' N : ℕ, ({ω' | (N : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
    intro ω
    cases h : T ω with
    | top =>
      have h1 : ∀ N : ℕ, ({ω' | (N : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) = 1 :=
        fun N ↦ by simp [h]
      simp_rw [h1]
      simp [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    | coe m =>
      have h1 : ∀ N : ℕ, ({ω' | (N : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =
          if N < m then (1 : ℝ≥0∞) else 0 := by
        intro N
        by_cases hNm : N < m
        · simp [h, hNm]
        · simp [h, hNm]
      simp_rw [h1]
      rw [tsum_eq_sum (s := Finset.range m) (fun N hN ↦ ite_eq_right_iff.mpr (by simpa using hN)),
        Finset.sum_congr rfl
          (fun N hN ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hN) h)]
      simp
  have hgt : ∀ N : ℕ, MeasurableSet {ω | (N : ℕ∞) < T ω} := fun N ↦
    hT (MeasurableSet.of_discrete (s := Set.Ioi (N : ℕ∞)))
  simp_rw [hpoint]
  rw [lintegral_tsum (fun N ↦ (measurable_const.indicator (hgt N)).aemeasurable)]
  refine tsum_congr fun N ↦ ?_
  rw [lintegral_indicator (hgt N), setLIntegral_const, one_mul]

private lemma measurable_cusumStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, Measurable (Z n)) (b : ℝ) :
    Measurable (cusumStoppingTime Z b) := by
  have hmeas_proc : ∀ k, Measurable (cusumProcess Z k) := by
    intro k
    induction k with
    | zero =>
      rw [funext (cusumProcess_zero Z)]
      exact measurable_const
    | succ k ih =>
      rw [funext (cusumProcess_succ Z k)]
      exact (ih.add (hZ k)).max measurable_const
  have hle : ∀ n : ℕ, MeasurableSet {ω | cusumStoppingTime Z b ω ≤ (n : WithTop ℕ)} := by
    intro n
    have hset : {ω | cusumStoppingTime Z b ω ≤ (n : WithTop ℕ)} =
        ⋃ k ∈ Finset.range (n + 1), {ω | b ≤ cusumProcess Z k ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, cusumStoppingTime_le_iff, Nat.lt_succ_iff,
        Set.mem_iUnion, Finset.mem_range, exists_prop]
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_le measurable_const (hmeas_proc k)
  refine measurable_to_countable' fun a ↦ ?_
  cases a with
  | top =>
    have htop : (cusumStoppingTime Z b : Ω → ℕ∞) ⁻¹' {⊤} =
        (⋃ n : ℕ, {ω | cusumStoppingTime Z b ω ≤ (n : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      cases cusumStoppingTime Z b ω with
      | top => simp
      | coe m =>
        simp only [WithTop.coe_ne_top, false_iff, not_forall, not_le]
        exact ⟨m + 1, by simp⟩
    rw [htop]
    exact (MeasurableSet.iUnion hle).compl
  | coe n =>
    have hcoe : (cusumStoppingTime Z b) ⁻¹' {(n : WithTop ℕ)} =
        {ω | cusumStoppingTime Z b ω ≤ (n : WithTop ℕ)} \
          ⋃ k ∈ Finset.range n, {ω | cusumStoppingTime Z b ω ≤ (k : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and, not_le]
      cases cusumStoppingTime Z b ω with
      | top => simp
      | coe m =>
        by_cases hm : m = n
        · subst hm; simp
        · constructor
          · intro h
            exact absurd (WithTop.coe_inj.mp h) hm
          · rintro ⟨hmn, hall⟩
            have hmn' : m ≤ n := WithTop.coe_le_coe.mp hmn
            exact absurd (WithTop.coe_lt_coe.mp (hall m (lt_of_le_of_ne hmn' hm))) (lt_irrefl m)
    exact hcoe ▸ (hle n).diff (Finset.measurableSet_biUnion _ fun k _ ↦ hle k)

private lemma integral_finset_sum_bdd {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {M : ℝ}
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_bdd : ∀ j ω, |Z j ω| ≤ M) (S : Finset ℕ) :
    Integrable (fun ω ↦ ∑ j ∈ S, Z j ω) P ∧
      (∫ ω, (∑ j ∈ S, Z j ω) ∂P) = ∑ j ∈ S, ∫ ω, Z j ω ∂P := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S ha ih =>
    have ha_int : Integrable (Z a) P :=
      Integrable.of_bound (hZ_meas a).aestronglyMeasurable (max M 0)
        (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs] using (hZ_bdd a ω).trans (le_max_left M 0))
    refine ⟨?_, ?_⟩
    · have heq : (fun ω ↦ ∑ j ∈ insert a S, Z j ω) = fun ω ↦ Z a ω + ∑ j ∈ S, Z j ω := by
        ext ω; exact Finset.sum_insert ha
      rw [heq]
      exact ha_int.add ih.1
    · have heq : (fun ω ↦ ∑ j ∈ insert a S, Z j ω) = fun ω ↦ Z a ω + ∑ j ∈ S, Z j ω := by
        ext ω; exact Finset.sum_insert ha
      rw [heq, integral_add ha_int ih.1, Finset.sum_insert ha, ih.2]

variable {E : Type*} [MeasurableSpace E]

/-- **Theorem 6.2** (`\label{thm:false_alarm_lower_bound}`, following `Eq. (22)`): under pre-change
Doeblin minorization `IsDoeblinMinorized (P ^ l) lam phi` and stationary negative drift
`∫ ω, truncateScore M (s (pairProcessOfPath ω t)) ∂(noChangeLaw P π₀) = -δ` (`δ > 0`), for
every threshold `b > μ = 2 * ((l + 1) + 1) * M / lam`,
$$\mathbb{E}_\infty[T(b)] \ge \frac{2\sqrt{2}}{3}
\exp\!\left(\frac{4\delta(b - \mu)}{\mu^2}\right).$$ -/
theorem mtbfa_exponential_lower_bound (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (P : Kernel E E) [IsMarkovKernel P] {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (P ^ l) lam phi) (hlam0 : 0 < lam)
    {s : E × E → ℝ} (hs_meas : Measurable s) {M : ℝ} (hM : 0 < M)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ,
      ∫ ω, truncateScore M (s (pairProcessOfPath ω t)) ∂(noChangeLaw P π₀) = -δ)
    {b : ℝ}
    (hb : 2 * (((l + 1 : ℕ) : ℝ) + 1) * M / lam < b) :
    let μ := 2 * (((l + 1 : ℕ) : ℝ) + 1) * M / lam
    ENNReal.ofReal ((2 * Real.sqrt 2 / 3) * Real.exp (4 * δ * (b - μ) / μ ^ 2)) ≤
      mtbfa (truncatedSCUSUM s M b) P π₀ := by
  intro μ
  change μ < b at hb
  have hμ_pos : 0 < μ := by positivity
  have hb_pos : 0 < b := lt_trans hμ_pos hb
  let f : E × E → ℝ := fun p ↦ truncateScore M (s p)
  have hf_meas : Measurable f := (measurable_truncateScore M).comp hs_meas
  have hf_bdd : ∀ p, |f p| ≤ M := fun p ↦ abs_truncateScore_le hM.le (s p)
  let Z : ℕ → (ℕ → E) → ℝ := fun t ω ↦ f (pairProcessOfPath ω t)
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦
    hf_meas.comp (measurable_pairProcessOfPath_eval t)
  have hT_meas : Measurable (truncatedSCUSUM s M b) :=
    fun _ _ ↦ measurable_cusumStoppingTime hZ_meas b MeasurableSet.of_discrete
  have hT_ge_one : ∀ ω, (1 : ℕ∞) ≤ truncatedSCUSUM s M b ω :=
    one_le_truncatedSCUSUM s M hb_pos
  let A : ℝ := Real.exp (8 * δ * (b - μ) / μ ^ 2)
  have hA_gt_one : 1 < A := Real.one_lt_exp_iff.mpr (by positivity)
  let L : ℕ := ⌊(-1 + Real.sqrt (1 + 8 * A)) / 2⌋₊
  have ⟨hL_ge_1, hL_bound⟩ := floor_opt_quadratic_sum_bound hA_gt_one
  have hblock_tail : ∀ k m : ℕ, 1 ≤ m →
      (noChangeLaw P π₀).real {ω | b ≤ ∑ j ∈ Finset.Ico k (k + m), Z j ω} ≤ A⁻¹ := by
    intro k m hm
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let ε : ℝ := (b + (m : ℝ) * δ) / (m : ℝ)
    have hε_gt : μ < (m : ℝ) * ε := by
      have hmul : (m : ℝ) * ε = b + (m : ℝ) * δ := mul_div_cancel₀ _ (ne_of_gt hm_pos)
      rw [hmul]
      linarith [hb, mul_pos hm_pos hδ]
    have hint_block :
        (∫ ω', (∑ j ∈ Finset.Ico k (k + m), Z j ω') ∂(noChangeLaw P π₀)) = -((m : ℝ) * δ) := by
      rw [(integral_finset_sum_bdd (noChangeLaw P π₀) hZ_meas (fun j ω ↦ hf_bdd _) _).2]
      dsimp only [Z, f]
      simp_rw [hdrift]
      simp [Nat.card_Ico, nsmul_eq_mul]
    have hset_eq : {ω | b ≤ ∑ j ∈ Finset.Ico k (k + m), Z j ω} =
        {ω | (m : ℝ) * ε ≤ (∑ j ∈ Finset.Ico k (k + m), Z j ω) -
          ∫ ω', (∑ j ∈ Finset.Ico k (k + m), Z j ω') ∂(noChangeLaw P π₀)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hint_block]
      have hmul : (m : ℝ) * ε = b + (m : ℝ) * δ := mul_div_cancel₀ _ (ne_of_gt hm_pos)
      rw [hmul]
      constructor <;> intro h <;> linarith
    rw [hset_eq]
    have hhoeff := pairChain_block_hoeffding_ge_le π₀ P hD hlam0 hM hf_meas hf_bdd k m hε_gt
    have hexp_le : Real.exp (-2 * ((m : ℝ) * ε - μ) ^ 2 / ((m : ℝ) * μ ^ 2)) ≤ A⁻¹ := by
      rw [← Real.exp_neg]
      refine Real.exp_le_exp.mpr ?_
      have hmul : (m : ℝ) * ε = b + (m : ℝ) * δ := mul_div_cancel₀ _ (ne_of_gt hm_pos)
      rw [hmul]
      have hq := quadratic_lower_bound_eq31 b μ δ hμ_pos hm
      have hnum : -2 * (b + (m : ℝ) * δ - μ) ^ 2 / ((m : ℝ) * μ ^ 2) =
          -2 * ((b - μ + (m : ℝ) * δ) ^ 2 / ((m : ℝ) * μ ^ 2)) := by ring
      have hden : -(8 * δ * (b - μ) / μ ^ 2) = -2 * (4 * (b - μ) * δ / μ ^ 2) := by ring
      linarith
    exact hhoeff.trans hexp_le
  have hN_tail : ∀ N : ℕ, 1 ≤ N →
      ENNReal.ofReal (1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A)) ≤
        (noChangeLaw P π₀) {ω | (N : ℕ∞) < truncatedSCUSUM s M b ω} := by
    intro N hN
    let E_bad : Set (ℕ → E) :=
      ⋃ n ∈ Finset.Icc 1 N, ⋃ k ∈ Finset.range n, {ω | b ≤ ∑ j ∈ Finset.Ico k n, Z j ω}
    have hE_meas : MeasurableSet E_bad :=
      Finset.measurableSet_biUnion _ fun n _ ↦
        Finset.measurableSet_biUnion _ fun k _ ↦
          measurableSet_le measurable_const
            (Finset.measurable_sum _ fun j _ ↦ hZ_meas j)
    have hcompl_sub : {ω | (N : ℕ∞) < truncatedSCUSUM s M b ω}ᶜ ⊆ E_bad := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
      obtain ⟨n, hnN, hcusum⟩ := cusumStoppingTime_le_iff.mp hω
      rw [cusumProcess_eq_sup'_sum_Ico] at hcusum
      obtain ⟨k, hk, hsum⟩ := Finset.le_sup'_iff Finset.nonempty_range_add_one |>.mp hcusum
      have hkn : k < n := by
        by_contra hge
        have hemp : Finset.Ico k n = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp, Finset.sum_empty] at hsum
        linarith
      have hn1 : 1 ≤ n := by omega
      simp only [E_bad, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_range, exists_prop]
      exact ⟨n, ⟨hn1, hnN⟩, k, hkn, hsum⟩
    have hE_real : (noChangeLaw P π₀).real E_bad ≤
        (N : ℝ) * ((N : ℝ) + 1) / (2 * A) := by
      calc (noChangeLaw P π₀).real E_bad
          ≤ ∑ n ∈ Finset.Icc 1 N, (noChangeLaw P π₀).real
              (⋃ k ∈ Finset.range n, {ω | b ≤ ∑ j ∈ Finset.Ico k n, Z j ω}) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N,
              ∑ k ∈ Finset.range n, (noChangeLaw P π₀).real
                {ω | b ≤ ∑ j ∈ Finset.Ico k n, Z j ω} :=
            Finset.sum_le_sum fun n _ ↦ measureReal_biUnion_finset_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ _k ∈ Finset.range n, A⁻¹ := by
            refine Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun k hk ↦ ?_
            have hkn : k < n := Finset.mem_range.mp hk
            have hsub : n = k + (n - k) := by omega
            rw [hsub]
            exact hblock_tail k (n - k) (by omega)
        _ = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * A⁻¹ := by simp
        _ = ((N : ℝ) * ((N : ℝ) + 1) / 2) * A⁻¹ := by
            have hsum_nat : ∀ m : ℕ, (∑ n ∈ Finset.Icc 1 m, (n : ℝ)) =
                (m : ℝ) * ((m : ℝ) + 1) / 2 := by
              intro m
              induction m with
              | zero => simp
              | succ m ih =>
                rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
                push_cast; ring
            rw [← Finset.sum_mul, hsum_nat N]
        _ = (N : ℝ) * ((N : ℝ) + 1) / (2 * A) := by ring
    have hprob_ge : 1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A) ≤
        (noChangeLaw P π₀).real {ω | (N : ℕ∞) < truncatedSCUSUM s M b ω} := by
      have hcompl : (noChangeLaw P π₀).real E_bad + (noChangeLaw P π₀).real E_badᶜ = 1 := by
        rw [measureReal_add_measureReal_compl hE_meas]; simp
      have hmono : (noChangeLaw P π₀).real E_badᶜ ≤
          (noChangeLaw P π₀).real {ω | (N : ℕ∞) < truncatedSCUSUM s M b ω} := by
        have hsub2 : E_badᶜ ⊆ {ω | (N : ℕ∞) < truncatedSCUSUM s M b ω} :=
          compl_subset_comm.mp hcompl_sub
        exact measureReal_mono hsub2
      linarith
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hprob_ge
  rw [mtbfa_def, lintegral_enat_eq_tsum_meas_gt (noChangeLaw P π₀) hT_meas,
    tsum_eq_add_tsum_ite 0]
  have hzero_term : (noChangeLaw P π₀) {ω | ((0 : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω} = 1 := by
    have huniv : {ω | ((0 : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω} = Set.univ := by
      ext ω
      simp only [Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (hT_ge_one ω)
    rw [huniv, measure_univ]
  rw [hzero_term]
  have hfin_sum :
      (∑ N ∈ Finset.Icc 1 L, ENNReal.ofReal (1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A))) ≤
      ∑' N : ℕ, if N = 0 then (0 : ℝ≥0∞)
        else (noChangeLaw P π₀) {ω | (N : ℕ∞) < truncatedSCUSUM s M b ω} := by
    calc (∑ N ∈ Finset.Icc 1 L, ENNReal.ofReal (1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A)))
        ≤ ∑ N ∈ Finset.Icc 1 L, if N = 0 then (0 : ℝ≥0∞)
            else (noChangeLaw P π₀) {ω | (N : ℕ∞) < truncatedSCUSUM s M b ω} := by
          refine Finset.sum_le_sum fun N hN ↦ ?_
          have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          exact hN_tail N hN1
      _ ≤ ∑' N : ℕ, if N = 0 then (0 : ℝ≥0∞)
            else (noChangeLaw P π₀) {ω | (N : ℕ∞) < truncatedSCUSUM s M b ω} :=
          sum_le_tsum (Finset.Icc 1 L)
  have hofReal_sum :
      ENNReal.ofReal (1 + ∑ N ∈ Finset.Icc 1 L, (1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A))) ≤
      1 + ∑ N ∈ Finset.Icc 1 L, ENNReal.ofReal (1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A)) := by
    have hnonneg : ∀ N ∈ Finset.Icc 1 L, 0 ≤ 1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A) := by
      intro N hN
      have hNL : N ≤ L := (Finset.mem_Icc.mp hN).2
      have hL_le_2A : (L : ℝ) * ((L : ℝ) + 1) ≤ 2 * A := by
        have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (1 + 8 * A) :=
          Real.one_le_sqrt.mpr (by linarith)
        have h1 : (L : ℝ) ≤ (-1 + Real.sqrt (1 + 8 * A)) / 2 :=
          Nat.floor_le (by linarith)
        have h2 : 2 * (L : ℝ) + 1 ≤ Real.sqrt (1 + 8 * A) := by linarith
        have h3 : (2 * (L : ℝ) + 1) ^ 2 ≤ 1 + 8 * A := by
          calc (2 * (L : ℝ) + 1) ^ 2 ≤ Real.sqrt (1 + 8 * A) ^ 2 := by nlinarith
            _ = 1 + 8 * A := Real.sq_sqrt (by positivity)
        linarith
      have hN_le_2A : (N : ℝ) * ((N : ℝ) + 1) ≤ 2 * A := by
        have hNL' : (N : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hNL
        nlinarith
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hN_le_2A)
    rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg hnonneg),
      ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg hnonneg]
  have hsqrtA : Real.sqrt A = Real.exp (4 * δ * (b - μ) / μ ^ 2) := by
    dsimp only [A]
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1; ring
  have hcalc : ENNReal.ofReal ((2 * Real.sqrt 2 / 3) * Real.exp (4 * δ * (b - μ) / μ ^ 2)) ≤
      1 + ∑' N : ℕ, if N = 0 then (0 : ℝ≥0∞)
        else (noChangeLaw P π₀) {ω | (N : ℕ∞) < truncatedSCUSUM s M b ω} := by
    calc ENNReal.ofReal ((2 * Real.sqrt 2 / 3) * Real.exp (4 * δ * (b - μ) / μ ^ 2))
        = ENNReal.ofReal ((2 * Real.sqrt 2 / 3) * Real.sqrt A) := by rw [hsqrtA]
      _ ≤ ENNReal.ofReal (1 + ∑ N ∈ Finset.Icc 1 L, (1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A))) :=
          ENNReal.ofReal_le_ofReal hL_bound
      _ ≤ 1 + ∑ N ∈ Finset.Icc 1 L, ENNReal.ofReal (1 - (N : ℝ) * ((N : ℝ) + 1) / (2 * A)) :=
          hofReal_sum
      _ ≤ 1 + ∑' N : ℕ, if N = 0 then (0 : ℝ≥0∞)
            else (noChangeLaw P π₀) {ω | (N : ℕ∞) < truncatedSCUSUM s M b ω} := by
          gcongr
  refine hcalc.trans_eq ?_
  congr 1
  exact tsum_congr fun N ↦ by split_ifs <;> rfl

end FalseAlarmLowerBound

/-! ### 3. Theorem 7.1: Non-Asymptotic and Asymptotic Detection Delay Upper Bounds -/

section DetectionDelayUpperBound

variable {E : Type*} [MeasurableSpace E]

private lemma sum_exp_neg_sq_le_sqrt_pi {C : ℝ} (hC : 0 < C) (n₀ : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n₀ + 1), Real.exp (-C * (k : ℝ) ^ 2 / (2 * ((n₀ : ℝ) + 1)))) ≤
      Real.sqrt (2 * Real.pi * ((n₀ : ℝ) + 1) / C) := by
  let a : ℝ := C / (2 * ((n₀ : ℝ) + 1))
  have ha : 0 < a := by positivity
  have hstep (k : ℕ) (hk : k ∈ Finset.Icc 1 (n₀ + 1)) :
      Real.exp (-C * (k : ℝ) ^ 2 / (2 * ((n₀ : ℝ) + 1))) ≤
        ∫ x in Ioc ((k : ℝ) - 1) (k : ℝ), Real.exp (-a * x ^ 2) := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hconst : ∫ _x in Ioc ((k : ℝ) - 1) (k : ℝ),
        Real.exp (-C * (k : ℝ) ^ 2 / (2 * ((n₀ : ℝ) + 1))) =
        Real.exp (-C * (k : ℝ) ^ 2 / (2 * ((n₀ : ℝ) + 1))) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc]
      simp
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((integrable_exp_neg_mul_sq ha).integrableOn) measurableSet_Ioc fun x hx ↦ ?_
    obtain ⟨hx0, hxk⟩ := hx
    have hx_nonneg : 0 ≤ x := by linarith
    refine Real.exp_le_exp.mpr ?_
    have harg : -C * (k : ℝ) ^ 2 / (2 * ((n₀ : ℝ) + 1)) = -a * (k : ℝ) ^ 2 := by
      dsimp only [a]; ring
    rw [harg]
    have hsq : x ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hunion : ∀ m : ℕ,
      (∑ k ∈ Finset.Icc 1 m, ∫ x in Ioc ((k : ℝ) - 1) (k : ℝ), Real.exp (-a * x ^ 2)) =
      ∫ x in Ioc (0 : ℝ) (m : ℝ), Real.exp (-a * x ^ 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
      have hdisj : Disjoint (Ioc (0 : ℝ) (m : ℝ)) (Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
      have hunion_set : Ioc (0 : ℝ) (m : ℝ) ∪ Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ) =
          Ioc (0 : ℝ) ((m + 1 : ℕ) : ℝ) :=
        Set.Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg m) (by push_cast; linarith)
      have hstep_union := (setIntegral_union (μ := volume) hdisj measurableSet_Ioc
        (integrable_exp_neg_mul_sq ha).integrableOn
        (integrable_exp_neg_mul_sq ha).integrableOn).symm
      rw [hunion_set] at hstep_union
      convert hstep_union using 2
      push_cast; ring_nf
  calc (∑ k ∈ Finset.Icc 1 (n₀ + 1), Real.exp (-C * (k : ℝ) ^ 2 / (2 * ((n₀ : ℝ) + 1))))
      ≤ ∑ k ∈ Finset.Icc 1 (n₀ + 1),
          ∫ x in Ioc ((k : ℝ) - 1) (k : ℝ), Real.exp (-a * x ^ 2) :=
        Finset.sum_le_sum hstep
    _ = ∫ x in Ioc (0 : ℝ) ((n₀ + 1 : ℕ) : ℝ), Real.exp (-a * x ^ 2) := hunion (n₀ + 1)
    _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) :=
        setIntegral_mono_set (integrable_exp_neg_mul_sq ha).integrableOn
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    _ = Real.sqrt (Real.pi / a) / 2 := integral_gaussian_Ioi a
    _ ≤ Real.sqrt (2 * Real.pi * ((n₀ : ℝ) + 1) / C) := by
        have hpi : Real.pi / a = 2 * Real.pi * ((n₀ : ℝ) + 1) / C := by
          dsimp only [a]; field_simp [ne_of_gt hC]
        rw [hpi]
        linarith [Real.sqrt_nonneg (2 * Real.pi * ((n₀ : ℝ) + 1) / C)]

private lemma tsum_exp_neg_lin_le_integral {C : ℝ} (hC : 0 < C) (n₀ : ℕ) :
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (-C * ((k + (n₀ + 2) : ℕ) : ℝ) / 2))) ≤
      ENNReal.ofReal ((2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2)) := by
  let a : ℝ := C / 2
  have ha : 0 < a := by positivity
  have hstep (k : ℕ) :
      Real.exp (-C * ((k + (n₀ + 2) : ℕ) : ℝ) / 2) ≤
        ∫ x in Ioc (((n₀ + 1 : ℕ) : ℝ) + (k : ℝ)) (((n₀ + 1 : ℕ) : ℝ) + (k : ℝ) + 1),
          Real.exp (-a * x) := by
    have hconst : ∫ _x in Ioc (((n₀ + 1 : ℕ) : ℝ) + (k : ℝ)) (((n₀ + 1 : ℕ) : ℝ) + (k : ℝ) + 1),
        Real.exp (-C * ((k + (n₀ + 2) : ℕ) : ℝ) / 2) =
        Real.exp (-C * ((k + (n₀ + 2) : ℕ) : ℝ) / 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc]
      simp
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) (((n₀ + 1 : ℕ) : ℝ) + (k : ℝ))).mono_set
        Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun x hx ↦ ?_
    obtain ⟨_, hxk⟩ := hx
    refine Real.exp_le_exp.mpr ?_
    have harg : -C * ((k + (n₀ + 2) : ℕ) : ℝ) / 2 =
        -a * (((n₀ + 1 : ℕ) : ℝ) + (k : ℝ) + 1) := by
      dsimp only [a]; push_cast; ring
    rw [harg]
    nlinarith
  have hpart (N : ℕ) :
      (∑ k ∈ Finset.range N,
        ENNReal.ofReal (Real.exp (-C * ((k + (n₀ + 2) : ℕ) : ℝ) / 2))) ≤
      ENNReal.ofReal ((2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2)) := by
    have hreal_part :
        (∑ k ∈ Finset.range N, Real.exp (-C * ((k + (n₀ + 2) : ℕ) : ℝ) / 2)) ≤
        (2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2) := by
      have hunion : ∀ m : ℕ,
          (∑ k ∈ Finset.range m,
            ∫ x in Ioc (((n₀ + 1 : ℕ) : ℝ) + (k : ℝ)) (((n₀ + 1 : ℕ) : ℝ) + (k : ℝ) + 1),
              Real.exp (-a * x)) =
          ∫ x in Ioc ((n₀ + 1 : ℕ) : ℝ) (((n₀ + 1 : ℕ) : ℝ) + (m : ℝ)),
            Real.exp (-a * x) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hdisj : Disjoint (Ioc ((n₀ + 1 : ℕ) : ℝ) (((n₀ + 1 : ℕ) : ℝ) + (m : ℝ)))
              (Ioc (((n₀ + 1 : ℕ) : ℝ) + (m : ℝ)) (((n₀ + 1 : ℕ) : ℝ) + (m : ℝ) + 1)) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
          have hunion_set : Ioc ((n₀ + 1 : ℕ) : ℝ) (((n₀ + 1 : ℕ) : ℝ) + (m : ℝ)) ∪
              Ioc (((n₀ + 1 : ℕ) : ℝ) + (m : ℝ)) (((n₀ + 1 : ℕ) : ℝ) + (m : ℝ) + 1) =
              Ioc ((n₀ + 1 : ℕ) : ℝ) (((n₀ + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) := by
            have h := Set.Ioc_union_Ioc_eq_Ioc
              (le_add_of_nonneg_right (Nat.cast_nonneg m))
              (by linarith : (((n₀ + 1 : ℕ) : ℝ) + (m : ℝ)) ≤ (((n₀ + 1 : ℕ) : ℝ) + (m : ℝ) + 1))
            convert h using 2
            push_cast; ring
          have hstep_union := (setIntegral_union (μ := volume) hdisj measurableSet_Ioc
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) ((n₀ + 1 : ℕ) : ℝ)).mono_set
              Set.Ioc_subset_Ioi_self)
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) ((n₀ + 1 : ℕ) : ℝ)).mono_set
              (Set.Ioc_subset_Ioc_left (le_add_of_nonneg_right (Nat.cast_nonneg m)) |>.trans
                Set.Ioc_subset_Ioi_self))).symm
          rw [hunion_set] at hstep_union
          exact hstep_union
      calc (∑ k ∈ Finset.range N, Real.exp (-C * ((k + (n₀ + 2) : ℕ) : ℝ) / 2))
          ≤ ∑ k ∈ Finset.range N,
              ∫ x in Ioc (((n₀ + 1 : ℕ) : ℝ) + (k : ℝ)) (((n₀ + 1 : ℕ) : ℝ) + (k : ℝ) + 1),
                Real.exp (-a * x) := Finset.sum_le_sum fun k _ ↦ hstep k
        _ = ∫ x in Ioc ((n₀ + 1 : ℕ) : ℝ) (((n₀ + 1 : ℕ) : ℝ) + (N : ℝ)),
              Real.exp (-a * x) := hunion N
        _ ≤ ∫ x in Ioi ((n₀ + 1 : ℕ) : ℝ), Real.exp (-a * x) :=
            setIntegral_mono_set
              (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) ((n₀ + 1 : ℕ) : ℝ))
              (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
              (Eventually.of_forall Set.Ioc_subset_Ioi_self)
        _ = -Real.exp (-a * ((n₀ + 1 : ℕ) : ℝ)) / (-a) :=
            integral_exp_mul_Ioi (neg_lt_zero.mpr ha) ((n₀ + 1 : ℕ) : ℝ)
        _ = (2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2) := by
            dsimp only [a]; push_cast
            field_simp [ne_of_gt hC]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
    exact ENNReal.ofReal_le_ofReal hreal_part
  exact ENNReal.tsum_le_of_sum_range_le hpart

private lemma enat_tsum_nat_add (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' n : ℕ, f n) = (∑ n ∈ Finset.range m, f n) + ∑' k : ℕ, f (k + m) := by
  apply le_antisymm
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hunion : s = s.filter (· < m) ∪ s.filter (m ≤ ·) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        by_cases hxm : x < m
        · exact Or.inl ⟨hx, hxm⟩
        · exact Or.inr ⟨hx, Nat.le_of_not_lt hxm⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint (s.filter (· < m)) (s.filter (m ≤ ·)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_filter] at hx1 hx2; omega
    rw [hunion, Finset.sum_union hdisj]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun _ _ _ ↦ bot_le)
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact hx.2
    · let s₂ := s.filter (m ≤ ·)
      let t := s₂.image (· - m)
      have hsub : ∑ x ∈ s₂, f x = ∑ k ∈ t, f (k + m) := by
        refine Finset.sum_nbij' (· - m) (· + m)
          (fun x hx ↦ Finset.mem_image_of_mem _ hx)
          (fun k hk ↦ ?_) (fun x hx ↦ ?_) (fun k _ ↦ by omega) (fun x hx ↦ ?_)
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
          have hm : m ≤ x := (Finset.mem_filter.mp hx).2
          rwa [Nat.sub_add_cancel hm]
        · have hm : m ≤ x := (Finset.mem_filter.mp hx).2
          exact Nat.sub_add_cancel hm
        · have hm : m ≤ x := (Finset.mem_filter.mp hx).2
          rw [Nat.sub_add_cancel hm]
      rw [hsub]
      exact sum_le_tsum t
  · rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum, ENNReal.add_iSup]
    refine iSup_le fun t ↦ ?_
    let s₁ := Finset.range m
    let s₂ := t.image (· + m)
    have hdisj : Disjoint s₁ s₂ :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx2
        simp only [s₁, Finset.mem_range] at hx1; omega
    have hsum2 : ∑ k ∈ t, f (k + m) = ∑ x ∈ s₂, f x :=
      (Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h).symm
    rw [hsum2, ← Finset.sum_union hdisj]
    exact le_iSup (fun s : Finset ℕ ↦ ∑ x ∈ s, f x) (s₁ ∪ s₂)

/-- **Theorem 7.1 (non-asymptotic upper bound)** (`\label{thm:Delay_upper_bound}`,
unnumbered bound following `Eq. (34)`):
under post-change Doeblin minorization `IsDoeblinMinorized (Q ^ l) lam phi` (`lam > 0`) and
stationary positive drift `∫ ω, truncateScore M (s (pairProcessOfPath ω t)) ∂(noChangeLaw Q π₀) = I`
with `0 < I`, setting $\mu = 2((l + 1) + 1)M/\lambda$, $n_0 = \lfloor (b + \mu)/I \rfloor$, and
$C = 2I^2/\mu^2$, for every threshold $b \in \mathbb{R}$:
$$\mathbb{E}_1[T(b)] \le 1 + n_0 + 1 + \sqrt{\frac{2\pi(n_0 + 1)}{C}}
+ \frac{2}{C}\exp\!\left(-\frac{C(n_0 + 1)}{2}\right).$$ -/
theorem detection_delay_nonasymptotic_upper_bound (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (Q : Kernel E E) [IsMarkovKernel Q] {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (Q ^ l) lam phi) (hlam0 : 0 < lam)
    {s : E × E → ℝ} (hs_meas : Measurable s) {M : ℝ} (hM : 0 < M)
    {I : ℝ} (hI : 0 < I)
    (hdrift : ∀ t : ℕ,
      ∫ ω, truncateScore M (s (pairProcessOfPath ω t)) ∂(noChangeLaw Q π₀) = I)
    (b : ℝ) :
    let μ := 2 * (((l + 1 : ℕ) : ℝ) + 1) * M / lam
    let n₀ : ℕ := ⌊(b + μ) / I⌋₊
    let C : ℝ := 2 * I ^ 2 / μ ^ 2
    mtbfa (truncatedSCUSUM s M b) Q π₀ ≤
      ENNReal.ofReal (1 + (n₀ : ℝ) + 1 +
        Real.sqrt (2 * Real.pi * ((n₀ : ℝ) + 1) / C) +
        (2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2)) := by
  intro μ n₀ C
  have hμ_pos : 0 < μ := by positivity
  have hC_pos : 0 < C := by positivity
  let f : E × E → ℝ := fun p ↦ truncateScore M (s p)
  have hf_meas : Measurable f := (measurable_truncateScore M).comp hs_meas
  have hf_bdd : ∀ p, |f p| ≤ M := fun p ↦ abs_truncateScore_le hM.le (s p)
  let Z : ℕ → (ℕ → E) → ℝ := fun t ω ↦ f (pairProcessOfPath ω t)
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦
    hf_meas.comp (measurable_pairProcessOfPath_eval t)
  have hT_meas : Measurable (truncatedSCUSUM s M b) :=
    fun _ _ ↦ measurable_cusumStoppingTime hZ_meas b MeasurableSet.of_discrete
  have hn₀_gt : (b + μ) / I < (n₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have htail_bound : ∀ n : ℕ, n₀ + 1 ≤ n →
      (noChangeLaw Q π₀) {ω | (n : ℕ∞) < truncatedSCUSUM s M b ω} ≤
        ENNReal.ofReal (Real.exp (-C * ((n - (n₀ + 1) : ℕ) : ℝ) ^ 2 / (n : ℝ))) := by
    intro n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnI_gt : b + μ < (n : ℝ) * I := by
      have h1 : (b + μ) / I < (n : ℝ) := lt_of_lt_of_le hn₀_gt (by exact_mod_cast hn)
      exact (div_lt_iff₀ hI).mp h1
    let ε : ℝ := ((n : ℝ) * I - b) / (n : ℝ)
    have hε_gt : μ < (n : ℝ) * ε := by
      have hmul : (n : ℝ) * ε = (n : ℝ) * I - b := mul_div_cancel₀ _ (ne_of_gt hn_pos)
      rw [hmul]; linarith
    have hint_block :
        (∫ ω', (∑ j ∈ Finset.Ico 0 (0 + n), Z j ω') ∂(noChangeLaw Q π₀)) = (n : ℝ) * I := by
      rw [(integral_finset_sum_bdd (noChangeLaw Q π₀) hZ_meas (fun j ω ↦ hf_bdd _) _).2]
      dsimp only [Z, f]
      simp_rw [hdrift]
      simp [nsmul_eq_mul]
    have hsub_event : {ω | (n : ℕ∞) < truncatedSCUSUM s M b ω} ⊆
        {ω | (∑ j ∈ Finset.Ico 0 (0 + n), Z j ω) -
          ∫ ω', (∑ j ∈ Finset.Ico 0 (0 + n), Z j ω') ∂(noChangeLaw Q π₀) ≤ -((n : ℝ) * ε)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hlt := cusumProcess_lt_of_lt_cusumStoppingTime hω
      have hsum_le : (∑ j ∈ Finset.Ico 0 n, Z j ω) ≤ cusumProcess Z n ω := by
        rw [Nat.Ico_zero_eq_range]
        exact sum_range_le_cusumProcess Z n ω
      rw [hint_block]
      have hmul : (n : ℝ) * ε = (n : ℝ) * I - b := mul_div_cancel₀ _ (ne_of_gt hn_pos)
      rw [hmul, zero_add]
      linarith
    have hhoeff := pairChain_block_hoeffding_le_le π₀ Q hD hlam0 hM hf_meas hf_bdd 0 n hε_gt
    have hexp_le : Real.exp (-2 * ((n : ℝ) * ε - μ) ^ 2 / ((n : ℝ) * μ ^ 2)) ≤
        Real.exp (-C * ((n - (n₀ + 1) : ℕ) : ℝ) ^ 2 / (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : (n : ℝ) * ε = (n : ℝ) * I - b := mul_div_cancel₀ _ (ne_of_gt hn_pos)
      rw [hmul]
      have hcast_sub : ((n - (n₀ + 1) : ℕ) : ℝ) = (n : ℝ) - ((n₀ : ℝ) + 1) := by
        rw [Nat.cast_sub hn]; push_cast; ring
      rw [hcast_sub]
      have hdiff_gt : 0 ≤ (n : ℝ) - ((n₀ : ℝ) + 1) := by
        have : ((n₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        push_cast at this; linarith
      have hdiff_le : (n : ℝ) - ((n₀ : ℝ) + 1) ≤ (n : ℝ) - (b + μ) / I := by linarith
      have hsq_le : ((n : ℝ) - ((n₀ : ℝ) + 1)) ^ 2 ≤ ((n : ℝ) - (b + μ) / I) ^ 2 := by
        nlinarith
      have hC_eq : -C * ((n : ℝ) - ((n₀ : ℝ) + 1)) ^ 2 / (n : ℝ) =
          -2 * (I * ((n : ℝ) - ((n₀ : ℝ) + 1))) ^ 2 / ((n : ℝ) * μ ^ 2) := by
        dsimp only [C]; field_simp [ne_of_gt hμ_pos]
      have hI_eq : I * ((n : ℝ) - (b + μ) / I) = (n : ℝ) * I - b - μ := by
        field_simp [ne_of_gt hI]; ring
      have hsq_mul : (I * ((n : ℝ) - ((n₀ : ℝ) + 1))) ^ 2 ≤ ((n : ℝ) * I - b - μ) ^ 2 := by
        rw [← hI_eq]
        nlinarith [sq_pos_of_pos hI]
      rw [hC_eq]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub_event).trans (hhoeff.trans hexp_le))
  rw [mtbfa_def, lintegral_enat_eq_tsum_meas_gt (noChangeLaw Q π₀) hT_meas]
  rw [enat_tsum_nat_add _ (n₀ + 1)]
  have hhead_le : (∑ n ∈ Finset.range (n₀ + 1),
      (noChangeLaw Q π₀) {ω | (n : ℕ∞) < truncatedSCUSUM s M b ω}) ≤
      ENNReal.ofReal (1 + (n₀ : ℝ)) := by
    calc (∑ n ∈ Finset.range (n₀ + 1),
          (noChangeLaw Q π₀) {ω | (n : ℕ∞) < truncatedSCUSUM s M b ω})
        ≤ ∑ _n ∈ Finset.range (n₀ + 1), (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun _ _ ↦ prob_le_one
      _ = ((n₀ + 1 : ℕ) : ℝ≥0∞) := by simp
      _ = ENNReal.ofReal (1 + (n₀ : ℝ)) := by
          simp [ENNReal.ofReal_add, add_comm]
  have htail_tsum :
      (∑' k : ℕ, (noChangeLaw Q π₀)
        {ω | ((k + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω}) ≤
      ENNReal.ofReal (1 + Real.sqrt (2 * Real.pi * ((n₀ : ℝ) + 1) / C) +
        (2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2)) := by
    rw [enat_tsum_nat_add _ 1, Finset.range_one, Finset.sum_singleton]
    have hk0_le : (noChangeLaw Q π₀)
        {ω | ((0 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω} ≤ 1 := prob_le_one
    rw [enat_tsum_nat_add (fun j ↦ (noChangeLaw Q π₀)
        {ω | ((j + 1 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω}) (n₀ + 1)]
    have hmid_le :
        (∑ j ∈ Finset.range (n₀ + 1), (noChangeLaw Q π₀)
          {ω | ((j + 1 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω}) ≤
        ENNReal.ofReal (Real.sqrt (2 * Real.pi * ((n₀ : ℝ) + 1) / C)) := by
      have hreidx :
          (∑ j ∈ Finset.range (n₀ + 1), (noChangeLaw Q π₀)
            {ω | ((j + 1 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω}) ≤
          ∑ k ∈ Finset.Icc 1 (n₀ + 1),
            ENNReal.ofReal (Real.exp (-C * (k : ℝ) ^ 2 / (2 * ((n₀ : ℝ) + 1)))) := by
        have hsum_eq :
            (∑ j ∈ Finset.range (n₀ + 1), (noChangeLaw Q π₀)
              {ω | ((j + 1 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω}) =
            ∑ k ∈ Finset.Icc 1 (n₀ + 1), (noChangeLaw Q π₀)
              {ω | ((k + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω} := by
          refine Finset.sum_nbij' (fun j ↦ j + 1) (fun k ↦ k - 1)
            (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
            (fun _ _ ↦ rfl)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
            (fun _ _ ↦ rfl)
        rw [hsum_eq]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_le : k ≤ n₀ + 1 := (Finset.mem_Icc.mp hk).2
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        refine (htail_bound (k + (n₀ + 1)) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hsub_id : k + (n₀ + 1) - (n₀ + 1) = k := by omega
        rw [hsub_id]
        refine Real.exp_le_exp.mpr ?_
        have hden_le : ((k + (n₀ + 1) : ℕ) : ℝ) ≤ 2 * ((n₀ : ℝ) + 1) := by
          have : (k : ℝ) ≤ (n₀ : ℝ) + 1 := by exact_mod_cast hk_le
          push_cast; linarith
        have hnum_nonpos : -C * (k : ℝ) ^ 2 ≤ 0 := by
          have : 0 ≤ C * (k : ℝ) ^ 2 := by positivity
          linarith
        have hpos1 : 0 < ((k + (n₀ + 1) : ℕ) : ℝ) := by positivity
        have hpos2 : 0 < 2 * ((n₀ : ℝ) + 1) := by positivity
        rw [div_le_div_iff₀ hpos1 hpos2]
        nlinarith
      calc (∑ j ∈ Finset.range (n₀ + 1), (noChangeLaw Q π₀)
            {ω | ((j + 1 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω})
          ≤ ∑ k ∈ Finset.Icc 1 (n₀ + 1),
              ENNReal.ofReal (Real.exp (-C * (k : ℝ) ^ 2 / (2 * ((n₀ : ℝ) + 1)))) := hreidx
        _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (n₀ + 1),
              Real.exp (-C * (k : ℝ) ^ 2 / (2 * ((n₀ : ℝ) + 1)))) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _).symm
        _ ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi * ((n₀ : ℝ) + 1) / C)) :=
            ENNReal.ofReal_le_ofReal (sum_exp_neg_sq_le_sqrt_pi hC_pos n₀)
    have hfar_le :
        (∑' r : ℕ, (noChangeLaw Q π₀)
          {ω | ((r + (n₀ + 1) + 1 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω}) ≤
        ENNReal.ofReal ((2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2)) := by
      have hterm_le : ∀ r : ℕ,
          (noChangeLaw Q π₀)
            {ω | ((r + (n₀ + 1) + 1 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω} ≤
          ENNReal.ofReal (Real.exp (-C * ((r + (n₀ + 2) : ℕ) : ℝ) / 2)) := by
        intro r
        refine (htail_bound (r + (n₀ + 1) + 1 + (n₀ + 1)) (by omega)).trans
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        have hsub_id : r + (n₀ + 1) + 1 + (n₀ + 1) - (n₀ + 1) = r + (n₀ + 2) := by omega
        rw [hsub_id]
        have hpos1 : 0 < ((r + (n₀ + 1) + 1 + (n₀ + 1) : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hpos1 (by norm_num : (0 : ℝ) < 2)]
        have h1 : ((r + (n₀ + 1) + 1 + (n₀ + 1) : ℕ) : ℝ) ≤
            2 * ((r + (n₀ + 2) : ℕ) : ℝ) := by push_cast; linarith
        have h2 : 0 ≤ C * ((r + (n₀ + 2) : ℕ) : ℝ) := by positivity
        have hmul_le : C * ((r + (n₀ + 2) : ℕ) : ℝ) * ((r + (n₀ + 1) + 1 + (n₀ + 1) : ℕ) : ℝ) ≤
            C * ((r + (n₀ + 2) : ℕ) : ℝ) * (2 * ((r + (n₀ + 2) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 h2
        linarith
      calc (∑' r : ℕ, (noChangeLaw Q π₀)
            {ω | ((r + (n₀ + 1) + 1 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω})
          ≤ ∑' r : ℕ, ENNReal.ofReal (Real.exp (-C * ((r + (n₀ + 2) : ℕ) : ℝ) / 2)) :=
            tsum_le_tsum hterm_le
        _ ≤ ENNReal.ofReal ((2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2)) :=
            tsum_exp_neg_lin_le_integral hC_pos n₀
    calc (noChangeLaw Q π₀)
          {ω | ((0 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω} +
        ((∑ j ∈ Finset.range (n₀ + 1), (noChangeLaw Q π₀)
          {ω | ((j + 1 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω}) +
         ∑' r : ℕ, (noChangeLaw Q π₀)
          {ω | ((r + (n₀ + 1) + 1 + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω})
        ≤ 1 + (ENNReal.ofReal (Real.sqrt (2 * Real.pi * ((n₀ : ℝ) + 1) / C)) +
            ENNReal.ofReal ((2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2))) :=
          add_le_add hk0_le (add_le_add hmid_le hfar_le)
      _ = ENNReal.ofReal (1 + Real.sqrt (2 * Real.pi * ((n₀ : ℝ) + 1) / C) +
            (2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2)) := by
          rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity),
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), add_assoc]
  calc (∑ n ∈ Finset.range (n₀ + 1),
        (noChangeLaw Q π₀) {ω | (n : ℕ∞) < truncatedSCUSUM s M b ω}) +
      ∑' k : ℕ, (noChangeLaw Q π₀)
        {ω | ((k + (n₀ + 1) : ℕ) : ℕ∞) < truncatedSCUSUM s M b ω}
      ≤ ENNReal.ofReal (1 + (n₀ : ℝ)) +
        ENNReal.ofReal (1 + Real.sqrt (2 * Real.pi * ((n₀ : ℝ) + 1) / C) +
          (2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2)) := add_le_add hhead_le htail_tsum
    _ = ENNReal.ofReal (1 + (n₀ : ℝ) + 1 +
          Real.sqrt (2 * Real.pi * ((n₀ : ℝ) + 1) / C) +
          (2 / C) * Real.exp (-C * ((n₀ : ℝ) + 1) / 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Theorem 7.1 (asymptotic detection delay upper bound)** (`\label{thm:Delay_upper_bound}`,
unnumbered conclusion following `Eq. (34)`): as the detection threshold $b \to \infty$ (equivalently
$n_0(b) = \lfloor (b + \mu)/I \rfloor \to \infty$), $\mathbb{E}_1[T(b)] < \infty$ for all $b > 0$
and there exists an error term $\eta(b) \to 0$ such that
$\mathbb{E}_1[T(b)] \le 1 + n_0(b)\,(1 + \eta(b))$ for all $b \ge I$ (where $n_0(b) \ge 1$). -/
theorem detection_delay_asymptotic_upper_bound (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (Q : Kernel E E) [IsMarkovKernel Q] {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (Q ^ l) lam phi) (hlam0 : 0 < lam)
    {s : E × E → ℝ} (hs_meas : Measurable s) {M : ℝ} (hM : 0 < M)
    {I : ℝ} (hI : 0 < I)
    (hdrift : ∀ t : ℕ,
      ∫ ω, truncateScore M (s (pairProcessOfPath ω t)) ∂(noChangeLaw Q π₀) = I) :
    let μ := 2 * (((l + 1 : ℕ) : ℝ) + 1) * M / lam
    let n₀ : ℝ → ℕ := fun b ↦ ⌊(b + μ) / I⌋₊
    (∀ b > 0, mtbfa (truncatedSCUSUM s M b) Q π₀ < ⊤) ∧
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ b ≥ I, (mtbfa (truncatedSCUSUM s M b) Q π₀).toReal ≤ 1 + (n₀ b : ℝ) * (1 + η b) := by
  intro μ n₀
  have hμ_pos : 0 < μ := by positivity
  let C : ℝ := 2 * I ^ 2 / μ ^ 2
  have hC_pos : 0 < C := by positivity
  refine ⟨fun b _ ↦ lt_of_le_of_lt
    (detection_delay_nonasymptotic_upper_bound π₀ Q hD hlam0 hs_meas hM hI hdrift b)
    ENNReal.ofReal_lt_top, ?_⟩
  let err : ℕ → ℝ := fun m ↦
    (1 + Real.sqrt (2 * Real.pi * ((m : ℝ) + 1) / C) +
      (2 / C) * Real.exp (-C * ((m : ℝ) + 1) / 2)) / (m : ℝ)
  refine ⟨fun b ↦ err (n₀ b), ?_, fun b hbI ↦ ?_⟩
  · have hn₀_top : Tendsto n₀ atTop atTop :=
      tendsto_nat_floor_atTop.comp
        ((tendsto_atTop_add_const_right atTop μ tendsto_id).atTop_div_const hI)
    suffices herr_lim : Tendsto err atTop (𝓝 0) from herr_lim.comp hn₀_top
    have h_ev : err =ᶠ[atTop] fun m : ℕ ↦
        1 / (m : ℝ) + Real.sqrt (2 * Real.pi / C) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ) ^ 2) +
        (2 / C) * (Real.exp (-C * ((m : ℝ) + 1) / 2) / (m : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
      dsimp only [err]
      have hsqrt_split : Real.sqrt (2 * Real.pi * ((m : ℝ) + 1) / C) / (m : ℝ) =
          Real.sqrt (2 * Real.pi / C) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ) ^ 2) := by
        have h1 : 2 * Real.pi * ((m : ℝ) + 1) / C =
            (2 * Real.pi / C) * ((m : ℝ) + 1) := by ring
        rw [h1, Real.sqrt_mul (by positivity), mul_div_assoc]
        congr 1
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hm_pos.le]
      calc (1 + Real.sqrt (2 * Real.pi * ((m : ℝ) + 1) / C) +
            (2 / C) * Real.exp (-C * ((m : ℝ) + 1) / 2)) / (m : ℝ)
          = 1 / (m : ℝ) + Real.sqrt (2 * Real.pi * ((m : ℝ) + 1) / C) / (m : ℝ) +
            (2 / C) * (Real.exp (-C * ((m : ℝ) + 1) / 2) / (m : ℝ)) := by ring
        _ = 1 / (m : ℝ) + Real.sqrt (2 * Real.pi / C) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ) ^ 2) +
            (2 / C) * (Real.exp (-C * ((m : ℝ) + 1) / 2) / (m : ℝ)) := by rw [hsqrt_split]
    rw [tendsto_congr' h_ev]
    have h1 : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ) ^ 2) atTop (𝓝 0) := by
      have hrew : (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ) ^ 2) =
          fun m : ℕ ↦ 1 / (m : ℝ) + (1 / (m : ℝ)) ^ 2 := by
        ext m; field_simp
      rw [hrew]
      simpa using h1.add (h1.pow 2)
    have h2 : Tendsto (fun m : ℕ ↦
        Real.sqrt (2 * Real.pi / C) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp hratio)
    have hexp_zero : Tendsto (fun m : ℕ ↦ Real.exp (-C * ((m : ℝ) + 1) / 2) / (m : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun m : ℕ ↦ 1 / (m : ℝ)) ?_ h1
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp_le_one : Real.exp (-C * ((m : ℝ) + 1) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      exact div_le_div_of_nonneg_right hexp_le_one hm_pos.le
    have h3 : Tendsto (fun m : ℕ ↦
        (2 / C) * (Real.exp (-C * ((m : ℝ) + 1) / 2) / (m : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hexp_zero
    simpa using (h1.add h2).add h3
  · have hbound := detection_delay_nonasymptotic_upper_bound π₀ Q hD hlam0 hs_meas hM hI hdrift b
    have htoReal : (mtbfa (truncatedSCUSUM s M b) Q π₀).toReal ≤
        1 + (n₀ b : ℝ) + 1 + Real.sqrt (2 * Real.pi * ((n₀ b : ℝ) + 1) / C) +
        (2 / C) * Real.exp (-C * ((n₀ b : ℝ) + 1) / 2) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hn0_ge : 1 ≤ n₀ b :=
      Nat.le_floor (by rw [Nat.cast_one, one_le_div hI]; linarith)
    have hn0_pos : 0 < (n₀ b : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [err]
    have hmul : (n₀ b : ℝ) * (1 +
        (1 + Real.sqrt (2 * Real.pi * ((n₀ b : ℝ) + 1) / C) +
          (2 / C) * Real.exp (-C * ((n₀ b : ℝ) + 1) / 2)) / (n₀ b : ℝ)) =
        (n₀ b : ℝ) + (1 + Real.sqrt (2 * Real.pi * ((n₀ b : ℝ) + 1) / C) +
          (2 / C) * Real.exp (-C * ((n₀ b : ℝ) + 1) / 2)) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt hn0_pos)]
    linarith

end DetectionDelayUpperBound

end Papers.arxiv_2511_03953
