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

public import PaperLib.Probability.MarkovChain.DoeblinHoeffding
public import PaperLib.Probability.MarkovChain.Inhomogeneous
public import PaperLib.Statistics.Sequential.ChangePoint
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Change-Point Markov Model and Truncated SCUSUM Rule (`arXiv:2511.03953v1`, Sections 4–5)

Formalizes the Markov change-point model, performance criteria (`MTBFA` and `MD`), Doeblin's
ergodicity assumption and consecutive-pair Doeblin inheritance, the untruncated and truncated
score-based CUSUM (SCUSUM) stopping times, and exponential-tail drift preservation under
truncation.

## Main declarations

1. **Change-point Markov model and criteria** (`sec:model_formulation`, Eqs. (16)–(17)):
   `changePointKernel`, `noChangeLaw`, `changePointLaw`, `changePointLaw_zero`, `mtbfa`,
   `meanDelay`, `meanDelay_zero_of_one_le`.
2. **Doeblin's condition and consecutive-pair chain** (Assumption 4.1, Lemma 4.2):
   `pairProcessOfPath`, `hasLaw_pairProcessOfPath`, `pairKernel_isDoeblinMinorized`.
3. **SCUSUM stopping rules and score truncation** (`sec:algorithm_trunction`, Eqs. (18)–(19) and
   truncation definition): `truncateScore`, `truncateScore_eq_of_abs_le`,
   `truncateScore_eq_of_gt`, `truncateScore_eq_of_lt`, `abs_truncateScore_le`,
   `untruncatedSCUSUM`, `truncatedSCUSUM`, `cusumProcess_pair_eq_sup'_sum_Icc`.
4. **Truncation drift preservation** (Eqs. (20)–(21) and Section 5.2 Remark):
   `integral_truncateScore_eq_decomp`, `measureReal_lt_le_of_integrable_exp_abs`,
   `neg_leftTail_truncation_error_le`, `exists_threshold_integral_truncateScore_lt_zero`,
   `exists_threshold_integral_truncateScore_pos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.03953v1`), Sections 4–5:
* `\label{sec:model_formulation}` (Eqs. (16)–(17)): `changePointKernel`, `noChangeLaw`,
  `changePointLaw`, `mtbfa`, `meanDelay`.
* `\label{thm:Doeblin’s Condition}` (Assumption 4.1) & Lemma 4.2:
  `hasLaw_pairProcessOfPath`, `pairKernel_isDoeblinMinorized`.
* `\label{sec:algorithm_trunction}`, `\label{eq:no_truncation_alg}`,
  `\label{eq:truncated_algorithm}` (Eqs. (18)–(19) and truncation definition): `truncateScore`,
  `untruncatedSCUSUM`, `truncatedSCUSUM`.
* `\label{eq:E_truncate}`, `\label{eq:left_tail_bound}` (Eqs. (20)–(21) & Remark):
  `integral_truncateScore_eq_decomp`, `measureReal_lt_le_of_integrable_exp_abs`,
  `neg_leftTail_truncation_error_le`, `exists_threshold_integral_truncateScore_lt_zero`,
  `exists_threshold_integral_truncateScore_pos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_03953

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Change-Point Markov Chain Law and Performance Criteria (Section 4) -/

section ChangePointLaw

variable {E : Type*} [MeasurableSpace E]

/-- **Time-inhomogeneous change-point transition kernel**: uses pre-change kernel `P` for
steps `t < ν` and post-change kernel `Q` for steps `t ≥ ν`. -/
@[expose] def changePointKernel (P Q : Kernel E E) (ν t : ℕ) : Kernel E E :=
  if t < ν then P else Q

@[simp, grind =]
theorem changePointKernel_of_lt (P Q : Kernel E E) {ν t : ℕ} (ht : t < ν) :
    changePointKernel P Q ν t = P := by
  simp [changePointKernel, ht]

@[simp, grind =]
theorem changePointKernel_of_ge (P Q : Kernel E E) {ν t : ℕ} (ht : ν ≤ t) :
    changePointKernel P Q ν t = Q := by
  simp [changePointKernel, not_lt.mpr ht]

theorem changePointKernel_zero (P Q : Kernel E E) (t : ℕ) :
    changePointKernel P Q 0 t = Q :=
  changePointKernel_of_ge P Q (Nat.zero_le t)

instance instIsMarkovKernelChangePointKernel (P Q : Kernel E E)
    [IsMarkovKernel P] [IsMarkovKernel Q] (ν t : ℕ) :
    IsMarkovKernel (changePointKernel P Q ν t) := by
  by_cases ht : t < ν
  · rw [changePointKernel_of_lt P Q ht]; infer_instance
  · rw [changePointKernel_of_ge P Q (not_lt.mp ht)]; infer_instance

/-- **No-change path law** $\mathbb{P}_\infty$ on `ℕ → E`: homogeneous Markov chain starting
from initial distribution `π₀` with pre-change transition kernel `P`. -/
@[expose] def noChangeLaw (P : Kernel E E) [IsMarkovKernel P] (π₀ : Measure E) : Measure (ℕ → E) :=
  markovChainLaw π₀ P

theorem noChangeLaw_def (P : Kernel E E) [IsMarkovKernel P] (π₀ : Measure E) :
    noChangeLaw P π₀ = markovChainLaw π₀ P := rfl

instance instIsProbabilityMeasureNoChangeLaw (P : Kernel E E) [IsMarkovKernel P]
    (π₀ : Measure E) [IsProbabilityMeasure π₀] :
    IsProbabilityMeasure (noChangeLaw P π₀) := by
  rw [noChangeLaw_def]; infer_instance

/-- **Change-point path law** $\mathbb{P}_\nu$ on `ℕ → E`: Markov chain starting from `π₀`
that transitions under `P` before step `ν` and under `Q` from step `ν` onward. -/
@[expose] def changePointLaw (P Q : Kernel E E) [IsMarkovKernel P] [IsMarkovKernel Q]
    (π₀ : Measure E) (ν : ℕ) : Measure (ℕ → E) :=
  inhomMarkovChainLaw π₀ (changePointKernel P Q ν)

/-- When the change occurs at `ν = 0`, all transitions `X_{t} → X_{t+1}` follow the post-change
kernel `Q`, so `changePointLaw P Q π₀ 0` coincides with `noChangeLaw Q π₀` ($\mathbb{P}_1$). -/
theorem changePointLaw_zero (P Q : Kernel E E) [IsMarkovKernel P] [IsMarkovKernel Q]
    (π₀ : Measure E) :
    changePointLaw P Q π₀ 0 = noChangeLaw Q π₀ := by
  have hfun : changePointKernel P Q 0 = fun _ ↦ Q := funext (changePointKernel_zero P Q)
  simp only [changePointLaw, noChangeLaw, hfun, inhomMarkovChainLaw_const]

/-- **Mean Time Before False Alarm** (`Eq. (16)`):
$\mathrm{MTBFA}(T) \triangleq \mathbb{E}_\infty[T]$. -/
@[expose] def mtbfa (T : (ℕ → E) → ℕ∞) (P : Kernel E E) [IsMarkovKernel P]
    (π₀ : Measure E) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (T ω) ∂(noChangeLaw P π₀)

theorem mtbfa_def (T : (ℕ → E) → ℕ∞) (P : Kernel E E) [IsMarkovKernel P]
    (π₀ : Measure E) :
    mtbfa T P π₀ = ∫⁻ ω, ENat.toENNReal (T ω) ∂(noChangeLaw P π₀) := rfl

/-- **Mean Detection Delay** (`Eq. (17)`):
$\mathrm{MD}(T) \triangleq \mathbb{E}_\nu[T - \nu \mid T > \nu]$. -/
@[expose] def meanDelay (T : (ℕ → E) → ℕ∞) (P Q : Kernel E E) [IsMarkovKernel P] [IsMarkovKernel Q]
    (π₀ : Measure E) (ν : ℕ) : ℝ≥0∞ :=
  (∫⁻ ω, ENat.toENNReal (T ω - (ν : ℕ∞)) ∂(changePointLaw P Q π₀ ν)) /
    (changePointLaw P Q π₀ ν) {ω | (ν : ℕ∞) < T ω}

/-- At `ν = 0`, if `1 ≤ T ω` for all paths `ω` (as holds for every positive-threshold CUSUM
stopping time), then `meanDelay T P Q π₀ 0` equals $\mathbb{E}_1[T]$. -/
theorem meanDelay_zero_of_one_le {T : (ℕ → E) → ℕ∞} (hT : ∀ ω, (1 : ℕ∞) ≤ T ω)
    (P Q : Kernel E E) [IsMarkovKernel P] [IsMarkovKernel Q]
    (π₀ : Measure E) [IsProbabilityMeasure π₀] :
    meanDelay T P Q π₀ 0 = ∫⁻ ω, ENat.toENNReal (T ω) ∂(noChangeLaw Q π₀) := by
  have huniv : {ω | ((0 : ℕ) : ℕ∞) < T ω} = Set.univ := by
    ext ω
    simp only [Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (hT ω)
  rw [meanDelay, huniv, changePointLaw_zero, measure_univ, div_one]
  simp

end ChangePointLaw

/-! ### 2. Consecutive-Pair Markov Chain and Doeblin Inheritance (Assumption 4.1, Lemma 4.2) -/

section PairChain

variable {E : Type*} [MeasurableSpace E]

/-- **Consecutive-pair trajectory** `B_t = (X_t, X_{t+1})` associated with a path `ω : ℕ → E`. -/
@[expose] def pairProcessOfPath (ω : ℕ → E) (t : ℕ) : E × E :=
  (ω t, ω (t + 1))

omit [MeasurableSpace E] in
@[simp, grind =]
theorem pairProcessOfPath_apply (ω : ℕ → E) (t : ℕ) :
    pairProcessOfPath ω t = (ω t, ω (t + 1)) := rfl

theorem measurable_pairProcessOfPath_eval (t : ℕ) :
    Measurable (fun ω : ℕ → E ↦ pairProcessOfPath ω t) :=
  (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))

theorem measurable_pairProcessOfPath :
    Measurable (pairProcessOfPath (E := E)) :=
  Measurable.of_eval measurable_pairProcessOfPath_eval

/-- Under `markovChainLaw π₀ κ`, the consecutive-pair trajectory `t ↦ (ω t, ω (t + 1))` has the
canonical Markov chain path law `markovChainLaw (π₀ ⊗ₘ κ) κ.pairLiftKernel`. -/
theorem hasLaw_pairProcessOfPath (π₀ : Measure E) [IsFiniteMeasure π₀]
    (κ : Kernel E E) [IsMarkovKernel κ] :
    HasLaw pairProcessOfPath (markovChainLaw (π₀ ⊗ₘ κ) κ.pairLiftKernel)
      (markovChainLaw π₀ κ) := by
  refine (hasLaw_markovChainLaw_iff (π₀ ⊗ₘ κ) κ.pairLiftKernel
    (fun n ↦ (measurable_pairProcessOfPath_eval n).aemeasurable)).mpr ⟨?_, fun n ↦ ?_⟩
  · change (markovChainLaw π₀ κ).map (fun ω ↦ (ω 0, ω 1)) = π₀ ⊗ₘ κ
    rw [markovChainLaw_map_pair_succ (ν := π₀) (κ := κ) 0, markovChainLaw_map_eval_zero]
  · let φ : (Fin (n + 2) → E) × E → (Fin (n + 1) → E × E) × (E × E) := fun p ↦
      ((fun i : Fin (n + 1) ↦ (p.1 i.castSucc, p.1 i.succ)), (p.1 (Fin.last (n + 1)), p.2))
    let ψ : (Fin (n + 1) → E × E) → (Fin (n + 2) → E) := fun u ↦
      Fin.lastCases ((u (Fin.last n)).2) (fun i ↦ (u i).1)
    have hφ_meas : Measurable φ :=
      (Measurable.of_eval fun i ↦
        ((measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
          ((measurable_pi_apply i.succ).comp measurable_fst)).prodMk
        (((measurable_pi_apply (Fin.last (n + 1))).comp measurable_fst).prodMk measurable_snd)
    have hψ_meas : Measurable ψ := by
      refine Measurable.of_eval fun i ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [ψ, Fin.lastCases_last]
        exact (measurable_pi_apply (Fin.last n)).snd
      · simp only [ψ, Fin.lastCases_castSucc]
        exact (measurable_pi_apply j).fst
    have hcomp_lhs : (fun ω : ℕ → E ↦
        ((fun i : Fin (n + 1) ↦ pairProcessOfPath ω i.1), pairProcessOfPath ω (n + 1))) =
        φ ∘ fun ω : ℕ → E ↦ ((fun i : Fin (n + 2) ↦ ω i.1), ω (n + 2)) := by
      ext ω : 1
      simp only [Function.comp_apply, φ, pairProcessOfPath, Fin.val_castSucc, Fin.val_succ,
        Fin.val_last]
    have hcomp_pref : (fun ω : ℕ → E ↦ (fun i : Fin (n + 2) ↦ ω i.1)) =
        ψ ∘ fun ω : ℕ → E ↦ (fun i : Fin (n + 1) ↦ pairProcessOfPath ω i.1) := by
      ext ω i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [ψ, pairProcessOfPath]
      · simp [ψ, pairProcessOfPath]
    have hpref_meas :
        Measurable (fun ω : ℕ → E ↦ (fun i : Fin (n + 1) ↦ pairProcessOfPath ω i.1)) :=
      Measurable.of_eval fun i ↦ measurable_pairProcessOfPath_eval i.1
    rw [hcomp_lhs, ← Measure.map_map hφ_meas
      (((Measurable.of_eval fun i : Fin (n + 2) ↦ measurable_pi_apply i.1)).prodMk
        (measurable_pi_apply (n + 2))),
      markovChainLaw_map_prefix_succ_eq_compProd (ν := π₀) (κ := κ) (n + 1)]
    change (((markovChainLaw π₀ κ).map (fun ω : ℕ → E ↦ fun i : Fin (n + 2) ↦ ω i.1)) ⊗ₘ
      κ.comap (fun w : Fin (n + 2) → E ↦ w (Fin.last (n + 1))) (measurable_pi_apply _)).map φ =
      prefixLaw (markovChainLaw π₀ κ) (fun t ω ↦ pairProcessOfPath ω t) (n + 1) ⊗ₘ
        κ.pairLiftKernel.comap (fun w : Fin (n + 1) → E × E ↦ w (Fin.last n))
          (measurable_pi_apply _)
    rw [prefixLaw_def, blockLaw_def, hcomp_pref, ← Measure.map_map hψ_meas hpref_meas]
    ext S hS
    have hker1 : Measurable fun w : Fin (n + 2) → E ↦
        (κ.comap (fun w' : Fin (n + 2) → E ↦ w' (Fin.last (n + 1)))
          (measurable_pi_apply _)) w (Prod.mk w ⁻¹' (φ ⁻¹' S)) :=
      (κ.comap (fun w' : Fin (n + 2) → E ↦ w' (Fin.last (n + 1)))
        (measurable_pi_apply _)).measurable_kernel_prodMk_left (hφ_meas hS)
    have hker2 : Measurable fun u : Fin (n + 1) → E × E ↦
        (κ.pairLiftKernel.comap (fun w' : Fin (n + 1) → E × E ↦ w' (Fin.last n))
          (measurable_pi_apply _)) u (Prod.mk u ⁻¹' S) :=
      (κ.pairLiftKernel.comap (fun w' : Fin (n + 1) → E × E ↦ w' (Fin.last n))
        (measurable_pi_apply _)).measurable_kernel_prodMk_left hS
    rw [Measure.map_apply hφ_meas hS, Measure.compProd_apply (hφ_meas hS),
      Measure.compProd_apply hS, lintegral_map hker1 hψ_meas,
      lintegral_map (f := fun u ↦ ((κ.comap (fun w' : Fin (n + 2) → E ↦ w' (Fin.last (n + 1)))
        (measurable_pi_apply _)) (ψ u)) (Prod.mk (ψ u) ⁻¹' (φ ⁻¹' S)))
        (hker1.comp hψ_meas) hpref_meas,
      lintegral_map hker2 hpref_meas]
    refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    let u : Fin (n + 1) → E × E := fun i ↦ pairProcessOfPath ω i.1
    have hψ_u : ∀ i : Fin (n + 2), ψ u i = ω i.1 := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [ψ, u, pairProcessOfPath]
      · simp [ψ, u, pairProcessOfPath]
    have hψ_last : ψ u (Fin.last (n + 1)) = ω (n + 1) := hψ_u (Fin.last (n + 1))
    have hφ_eq (z : E) : φ (ψ u, z) = (u, (ω (n + 1), z)) := by
      ext : 1
      · ext i
        · dsimp only [φ]
          rw [hψ_u i.castSucc]
          simp only [Fin.val_castSucc, u, pairProcessOfPath]
        · dsimp only [φ]
          rw [hψ_u i.succ]
          simp only [Fin.val_succ, u, pairProcessOfPath]
      · simp only [φ, hψ_last]
    have hpre : (fun z ↦ (ψ u, z)) ⁻¹' (φ ⁻¹' S) =
        Prod.mk (ω (n + 1)) ⁻¹' (Prod.mk u ⁻¹' S) := by
      ext z
      simp only [Set.mem_preimage, hφ_eq]
    change (κ (ψ u (Fin.last (n + 1)))) ((fun z ↦ (ψ u, z)) ⁻¹' (φ ⁻¹' S)) =
      (κ.pairLiftKernel (u (Fin.last n))) (Prod.mk u ⁻¹' S)
    have hu_last : (u (Fin.last n)).2 = ω (n + 1) := by simp [u, pairProcessOfPath]
    rw [hψ_last, hpre, Kernel.pairLiftKernel_apply,
      Measure.compProd_apply (measurable_prodMk_left hS), hu_last]
    symm
    exact lintegral_dirac' (ω (n + 1))
      (Kernel.measurable_kernel_prodMk_left (measurable_prodMk_left hS))

/-- **Lemma 4.2** (`IsDoeblinMinorized.pairLiftKernel`): if `κ` satisfies `l`-step Doeblin
minorization `κ^l(x, ·) ≥ λ φ(·)`, then the consecutive-pair transition kernel `κ.pairLiftKernel`
satisfies `(l + 1)`-step Doeblin minorization with constant `λ` and minorizing probability measure
`φ ⊗ₘ κ`. -/
theorem pairKernel_isDoeblinMinorized {κ : Kernel E E} [IsMarkovKernel κ]
    {l : ℕ} {lam : ℝ} {phi : Measure E} (hD : IsDoeblinMinorized (κ ^ l) lam phi) :
    IsDoeblinMinorized (κ.pairLiftKernel ^ (l + 1)) lam (phi ⊗ₘ κ) :=
  hD.pairLiftKernel

end PairChain

/-! ### 3. Truncated and Untruncated SCUSUM Stopping Times (Section 5, Eqs. (18)–(19)) -/

section SCUSUM

variable {E : Type*} [MeasurableSpace E]

/-- **Score truncation function** $\varphi_M : \mathbb{R} \to \mathbb{R}$ (Section 5.2,
unnumbered display following `Eq. (19)`): clamps `x` to the symmetric interval `[-M, M]`. -/
@[expose] def truncateScore (M x : ℝ) : ℝ :=
  max (-M) (min M x)

omit [MeasurableSpace E] in
theorem truncateScore_def (M x : ℝ) : truncateScore M x = max (-M) (min M x) := rfl

omit [MeasurableSpace E] in
theorem truncateScore_eq_of_abs_le {M x : ℝ} (hx : |x| ≤ M) :
    truncateScore M x = x := by
  rw [abs_le] at hx
  simp [truncateScore, hx.1, hx.2]

omit [MeasurableSpace E] in
theorem truncateScore_eq_of_gt {M x : ℝ} (hM : 0 ≤ M) (hx : M < x) :
    truncateScore M x = M := by
  have h1 : min M x = M := min_eq_left hx.le
  simp [truncateScore, h1, show -M ≤ M by linarith]

omit [MeasurableSpace E] in
theorem truncateScore_eq_of_lt {M x : ℝ} (hM : 0 ≤ M) (hx : x < -M) :
    truncateScore M x = -M := by
  have h1 : min M x = x := min_eq_right (by linarith)
  simp [truncateScore, h1, hx.le]

omit [MeasurableSpace E] in
theorem abs_truncateScore_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |truncateScore M x| ≤ M := by
  rw [abs_le, truncateScore]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

omit [MeasurableSpace E] in
theorem measurable_truncateScore (M : ℝ) : Measurable (truncateScore M) :=
  (measurable_const.max (measurable_const.min measurable_id))

omit [MeasurableSpace E] in
theorem monotone_truncateScore (M : ℝ) : Monotone (truncateScore M) :=
  fun _ _ hxy ↦ max_le_max_left _ (min_le_min_left _ hxy)

/-- **Untruncated score-based CUSUM stopping time** $\widetilde{T}(b)$ (`Eq. (18)`):
first step `n ≥ 1` where $\max_{1 \le k \le n} \sum_{i=k}^n s(X_{i-1}, X_i) \ge b$. -/
@[expose] def untruncatedSCUSUM (s : E × E → ℝ) (b : ℝ) (ω : ℕ → E) : ℕ∞ :=
  cusumStoppingTime (fun t ω' ↦ s (pairProcessOfPath ω' t)) b ω

omit [MeasurableSpace E] in
theorem untruncatedSCUSUM_def (s : E × E → ℝ) (b : ℝ) (ω : ℕ → E) :
    untruncatedSCUSUM s b ω =
      cusumStoppingTime (fun t ω' ↦ s (pairProcessOfPath ω' t)) b ω := rfl

/-- **Truncated score-based CUSUM stopping time** $T(b)$ (`Eq. (19)`):
first step `n ≥ 1` where $\max_{1 \le k \le n} \sum_{i=k}^n \varphi_M(s(X_{i-1}, X_i)) \ge b$. -/
@[expose] def truncatedSCUSUM (s : E × E → ℝ) (M b : ℝ) (ω : ℕ → E) : ℕ∞ :=
  cusumStoppingTime (fun t ω' ↦ truncateScore M (s (pairProcessOfPath ω' t))) b ω

omit [MeasurableSpace E] in
theorem truncatedSCUSUM_def (s : E × E → ℝ) (M b : ℝ) (ω : ℕ → E) :
    truncatedSCUSUM s M b ω =
      cusumStoppingTime (fun t ω' ↦ truncateScore M (s (pairProcessOfPath ω' t))) b ω := rfl

omit [MeasurableSpace E] in
/-- Equivalence between the 0-indexed `cusumProcess` on consecutive pairs `(ω t, ω (t + 1))`
and the 1-indexed paper maximum $\max_{0 \le k \le n} \sum_{i=k+1}^n f(X_{i-1}, X_i)$. -/
theorem cusumProcess_pair_eq_sup'_sum_Icc (f : E × E → ℝ) (n : ℕ) (ω : ℕ → E) :
    cusumProcess (fun t ω' ↦ f (pairProcessOfPath ω' t)) n ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ ∑ i ∈ Finset.Icc (k + 1) n, f (ω (i - 1), ω i)) := by
  rw [cusumProcess_eq_sup'_sum_Ico]
  refine Finset.sup'_congr Finset.nonempty_range_add_one rfl fun k _ ↦ ?_
  refine Finset.sum_nbij' (fun j ↦ j + 1) (fun i ↦ i - 1)
    (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_Icc] at hi; rw [Finset.mem_Ico]; omega
  · rw [Finset.mem_Icc] at hi; omega

omit [MeasurableSpace E] in
theorem one_le_truncatedSCUSUM (s : E × E → ℝ) (M : ℝ) {b : ℝ} (hb : 0 < b) (ω : ℕ → E) :
    (1 : ℕ∞) ≤ truncatedSCUSUM s M b ω := by
  unfold truncatedSCUSUM
  exact one_le_cusumStoppingTime hb ω

omit [MeasurableSpace E] in
theorem one_le_untruncatedSCUSUM (s : E × E → ℝ) {b : ℝ} (hb : 0 < b) (ω : ℕ → E) :
    (1 : ℕ∞) ≤ untruncatedSCUSUM s b ω := by
  unfold untruncatedSCUSUM
  exact one_le_cusumStoppingTime hb ω

end SCUSUM

/-! ### 4. Truncation Drift Preservation Under Exponential Tails (Section 5.2, Eqs. (20)–(21)) -/

section DriftPreservation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Exact expectation decomposition of truncated random variables** (`Eq. (20)`):
$$\mathbb{E}[\varphi_M(X)] = \mathbb{E}[X]
  + \bigl(M\,\mathbb{P}(X > M) - \mathbb{E}[X \mathbf{1}_{\{X > M\}}]\bigr)
  - \bigl(\mathbb{E}[X \mathbf{1}_{\{X < -M\}}] + M\,\mathbb{P}(X < -M)\bigr).$$ -/
theorem integral_truncateScore_eq_decomp {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_int : Integrable X P) {M : ℝ} (hM : 0 ≤ M) :
    ∫ ω, truncateScore M (X ω) ∂P =
      ∫ ω, X ω ∂P +
        (M * P.real {ω | M < X ω} - ∫ ω in {ω | M < X ω}, X ω ∂P) -
        (∫ ω in {ω | X ω < -M}, X ω ∂P + M * P.real {ω | X ω < -M}) := by
  let S_hi : Set Ω := {ω | M < X ω}
  let S_lo : Set Ω := {ω | X ω < -M}
  let S_mid : Set Ω := {ω | -M ≤ X ω ∧ X ω ≤ M}
  have hS_hi : MeasurableSet S_hi := measurableSet_lt measurable_const hX_meas
  have hS_lo : MeasurableSet S_lo := measurableSet_lt hX_meas measurable_const
  have hS_mid : MeasurableSet S_mid :=
    (measurableSet_le measurable_const hX_meas).inter (measurableSet_le hX_meas measurable_const)
  have hdisj_lo_mid : Disjoint S_lo S_mid :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [S_lo, S_mid, Set.mem_ofPred_eq] at h1 h2; linarith
  have hdisj_lomid_hi : Disjoint (S_lo ∪ S_mid) S_hi :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [S_lo, S_mid, S_hi, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
      rcases h1 with h1 | h1 <;> linarith
  have huniv : S_lo ∪ S_mid ∪ S_hi = Set.univ := by
    ext ω
    simp only [S_lo, S_mid, S_hi, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_or_ge (X ω) (-M) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt (X ω) M with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  have htrunc_int : Integrable (fun ω ↦ truncateScore M (X ω)) P :=
    Integrable.of_bound ((measurable_truncateScore M).comp hX_meas).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_truncateScore_le hM (X ω))
  have hsplit_trunc : ∫ ω, truncateScore M (X ω) ∂P =
      (∫ ω in S_lo, truncateScore M (X ω) ∂P) +
      (∫ ω in S_mid, truncateScore M (X ω) ∂P) +
      (∫ ω in S_hi, truncateScore M (X ω) ∂P) := by
    rw [← setIntegral_univ (f := fun ω ↦ truncateScore M (X ω)), ← huniv,
      setIntegral_union hdisj_lomid_hi hS_hi htrunc_int.integrableOn htrunc_int.integrableOn,
      setIntegral_union hdisj_lo_mid hS_mid htrunc_int.integrableOn htrunc_int.integrableOn]
  have hsplit_X : ∫ ω, X ω ∂P =
      (∫ ω in S_lo, X ω ∂P) +
      (∫ ω in S_mid, X ω ∂P) +
      (∫ ω in S_hi, X ω ∂P) := by
    rw [← setIntegral_univ (f := X), ← huniv,
      setIntegral_union hdisj_lomid_hi hS_hi hX_int.integrableOn hX_int.integrableOn,
      setIntegral_union hdisj_lo_mid hS_mid hX_int.integrableOn hX_int.integrableOn]
  have h_lo : ∫ ω in S_lo, truncateScore M (X ω) ∂P = -M * P.real S_lo := by
    have hcongr : ∀ ω ∈ S_lo, truncateScore M (X ω) = -M := fun ω hω ↦
      truncateScore_eq_of_lt hM hω
    rw [setIntegral_congr_fun hS_lo hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  have h_mid : ∫ ω in S_mid, truncateScore M (X ω) ∂P = ∫ ω in S_mid, X ω ∂P := by
    refine setIntegral_congr_fun hS_mid fun ω hω ↦ truncateScore_eq_of_abs_le (abs_le.mpr hω)
  have h_hi : ∫ ω in S_hi, truncateScore M (X ω) ∂P = M * P.real S_hi := by
    have hcongr : ∀ ω ∈ S_hi, truncateScore M (X ω) = M := fun ω hω ↦
      truncateScore_eq_of_gt hM hω
    rw [setIntegral_congr_fun hS_hi hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  rw [hsplit_trunc, h_lo, h_mid, h_hi, hsplit_X]
  ring

/-- **Exponential lower-tail bound** (Section 5.2, between `Eq. (20)` and `Eq. (21)`): if
$\mathbb{E}[e^{\lambda |X|}] < \infty$
for some $\lambda > 0$, then $\mathbb{P}(X < x) \le \mathbb{E}[e^{\lambda |X|}]\,e^{\lambda x}$
for every $x \in \mathbb{R}$. -/
theorem measureReal_lt_le_of_integrable_exp_abs {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hexp : Integrable (fun ω ↦ Real.exp (lam * |X ω|)) P) (x : ℝ) :
    P.real {ω | X ω < x} ≤ (∫ ω, Real.exp (lam * |X ω|) ∂P) * Real.exp (lam * x) := by
  have hsub : {ω | X ω < x} ⊆ {ω | Real.exp (-lam * x) ≤ Real.exp (lam * |X ω|)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine Real.exp_le_exp.mpr ?_
    have hle : -x ≤ |X ω| := by linarith [neg_le_abs (X ω)]
    nlinarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hexp (Real.exp (-lam * x))
  calc P.real {ω | X ω < x}
      ≤ P.real {ω | Real.exp (-lam * x) ≤ Real.exp (lam * |X ω|)} := measureReal_mono hsub
    _ = (Real.exp (-lam * x) *
          P.real {ω | Real.exp (-lam * x) ≤ Real.exp (lam * |X ω|)}) * Real.exp (lam * x) := by
        rw [mul_assoc, mul_comm _ (Real.exp (lam * x)), ← mul_assoc, ← Real.exp_add]
        simp [neg_mul]
    _ ≤ (∫ ω, Real.exp (lam * |X ω|) ∂P) * Real.exp (lam * x) :=
        mul_le_mul_of_nonneg_right hmarkov (Real.exp_nonneg _)

/-- **Exponential decay of the left-tail truncation error** (`Eq. (21)`):
$$-\bigl(\mathbb{E}[X \mathbf{1}_{\{X < -M\}}] + M\,\mathbb{P}(X < -M)\bigr)
  \le \frac{\mathbb{E}[e^{\lambda |X|}]}{\lambda} e^{-\lambda M}.$$ -/
theorem neg_leftTail_truncation_error_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_int : Integrable X P)
    {lam : ℝ} (hlam : 0 < lam)
    (hexp : Integrable (fun ω ↦ Real.exp (lam * |X ω|)) P) (M : ℝ) :
    -(∫ ω in {ω | X ω < -M}, X ω ∂P + M * P.real {ω | X ω < -M}) ≤
      ((∫ ω, Real.exp (lam * |X ω|) ∂P) / lam) * Real.exp (-lam * M) := by
  let S_lo : Set Ω := {ω | X ω < -M}
  have hS_lo : MeasurableSet S_lo := measurableSet_lt hX_meas measurable_const
  let Y : Ω → ℝ := fun ω ↦ max 0 ((-X) ω - M)
  have hY_nonneg : 0 ≤ Y := fun _ ↦ le_max_left 0 _
  have hY_int : Integrable Y P :=
    (integrable_const (0 : ℝ)).sup (hX_int.neg.sub (integrable_const M))
  have hY_eq_ind : Y = S_lo.indicator (fun ω ↦ -X ω - M) := by
    ext ω
    by_cases hω : ω ∈ S_lo
    · have hx : X ω < -M := hω
      simp [Y, S_lo, hω, max_eq_right (by linarith : 0 ≤ -X ω - M)]
    · have hx : -M ≤ X ω := not_lt.mp hω
      simp [Y, S_lo, hω, max_eq_left (by linarith : -X ω - M ≤ 0)]
  have hint_Y : ∫ ω, Y ω ∂P =
      -(∫ ω in S_lo, X ω ∂P + M * P.real S_lo) := by
    rw [hY_eq_ind, integral_indicator hS_lo,
      integral_sub (f := fun ω ↦ -X ω) (g := fun _ ↦ M)
        hX_int.neg.integrableOn (integrable_const M).integrableOn,
      integral_neg, setIntegral_const, smul_eq_mul, mul_comm]
    ring
  rw [← hint_Y, hY_int.integral_eq_integral_meas_lt (ae_of_all _ hY_nonneg)]
  let C : ℝ := ∫ ω, Real.exp (lam * |X ω|) ∂P
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hslice_le : ∀ t ∈ Ioi (0 : ℝ),
      P.real {ω | t < Y ω} ≤ C * Real.exp (-lam * M) * Real.exp (-lam * t) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hset_eq : {ω | t < Y ω} = {ω | X ω < -(M + t)} := by
      ext ω
      simp only [Y, Pi.neg_apply, Set.mem_ofPred_eq, lt_max_iff]
      constructor
      · intro h
        rcases h with h0 | h1 <;> linarith
      · intro hx
        exact Or.inr (by linarith)
    rw [hset_eq]
    calc P.real {ω | X ω < -(M + t)}
        ≤ C * Real.exp (lam * -(M + t)) :=
          measureReal_lt_le_of_integrable_exp_abs hlam hexp (-(M + t))
      _ = C * Real.exp (-lam * M) * Real.exp (-lam * t) := by
          have hexp_eq : lam * -(M + t) = -lam * M + -lam * t := by ring
          rw [hexp_eq, Real.exp_add, mul_assoc]
  have htail_int : IntegrableOn (fun t ↦ C * Real.exp (-lam * M) * Real.exp (-lam * t)) (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul (C * Real.exp (-lam * M)))
  have hanti : Antitone (fun t : ℝ ↦ P.real {ω | t < Y ω}) := fun s t hst ↦
    measureReal_mono fun ω hω ↦ lt_of_le_of_lt hst hω
  have hY_tail_int : IntegrableOn (fun t ↦ P.real {ω | t < Y ω}) (Ioi 0) :=
    htail_int.mono' (Antitone.measurable hanti).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact hslice_le t ht)
  calc ∫ t in Ioi (0 : ℝ), P.real {ω | t < Y ω}
      ≤ ∫ t in Ioi (0 : ℝ), C * Real.exp (-lam * M) * Real.exp (-lam * t) :=
        setIntegral_mono_on hY_tail_int htail_int measurableSet_Ioi hslice_le
    _ = (C * Real.exp (-lam * M)) * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) :=
        MeasureTheory.integral_const_mul _ _
    _ = (C * Real.exp (-lam * M)) * (-Real.exp (-lam * 0) / (-lam)) := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
    _ = (C / lam) * Real.exp (-lam * M) := by
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
        ring

/-- **Negative drift preservation under truncation** (Section 5.2, following `Eq. (21)`): if
$\mathbb{E}[X] < 0$ and
$\mathbb{E}[e^{\lambda |X|}] < \infty$ for some $\lambda > 0$, then for all sufficiently large
truncation levels $M$, $\mathbb{E}[\varphi_M(X)] < 0$. -/
theorem exists_threshold_integral_truncateScore_lt_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_int : Integrable X P)
    (hX_neg : ∫ ω, X ω ∂P < 0) {lam : ℝ} (hlam : 0 < lam)
    (hexp : Integrable (fun ω ↦ Real.exp (lam * |X ω|)) P) :
    ∃ M₀ > 0, ∀ M ≥ M₀, ∫ ω, truncateScore M (X ω) ∂P < 0 := by
  let δ : ℝ := -(∫ ω, X ω ∂P)
  have hδ : 0 < δ := neg_pos.mpr hX_neg
  let C : ℝ := ∫ ω, Real.exp (lam * |X ω|) ∂P
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ Real.exp_nonneg _
  let K : ℝ := (C / lam) + 1
  have hK : 0 < K := by positivity
  let M₀ : ℝ := max 1 (Real.log (2 * K / δ) / lam)
  refine ⟨M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun M hM ↦ ?_⟩
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_trans (le_max_left _ _) hM)
  have hM_log : Real.log (2 * K / δ) / lam ≤ M := le_trans (le_max_right _ _) hM
  have hupper_nonpos : M * P.real {ω | M < X ω} - ∫ ω in {ω | M < X ω}, X ω ∂P ≤ 0 := by
    have hS_hi : MeasurableSet {ω | M < X ω} := measurableSet_lt measurable_const hX_meas
    have hle : M * P.real {ω | M < X ω} ≤ ∫ ω in {ω | M < X ω}, X ω ∂P := by
      have hconst : ∫ _ω in {ω | M < X ω}, M ∂P = M * P.real {ω | M < X ω} := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrable_const M).integrableOn hX_int.integrableOn hS_hi ?_
      intro ω hω
      exact le_of_lt hω
    linarith
  have hleft_le : -(∫ ω in {ω | X ω < -M}, X ω ∂P + M * P.real {ω | X ω < -M}) ≤ δ / 2 := by
    have h1 := neg_leftTail_truncation_error_le hX_meas hX_int hlam hexp M
    have hCK : C / lam ≤ K := by dsimp only [K]; linarith
    have hexp_le : Real.exp (-lam * M) ≤ δ / (2 * K) := by
      have harg : -lam * M ≤ -Real.log (2 * K / δ) := by
        have hmul : Real.log (2 * K / δ) ≤ lam * M := (div_le_iff₀' hlam).mp hM_log
        linarith
      calc Real.exp (-lam * M)
          ≤ Real.exp (-Real.log (2 * K / δ)) := Real.exp_le_exp.mpr harg
        _ = (2 * K / δ)⁻¹ := Real.exp_neg _ |>.trans (by rw [Real.exp_log (by positivity)])
        _ = δ / (2 * K) := inv_div _ _
    calc -(∫ ω in {ω | X ω < -M}, X ω ∂P + M * P.real {ω | X ω < -M})
        ≤ (C / lam) * Real.exp (-lam * M) := h1
      _ ≤ K * (δ / (2 * K)) :=
          mul_le_mul hCK hexp_le (Real.exp_nonneg _) hK.le
      _ = δ / 2 := by field_simp [ne_of_gt hK]
  rw [integral_truncateScore_eq_decomp hX_meas hX_int hM_nonneg]
  have hEX : ∫ ω, X ω ∂P = -δ := by dsimp only [δ]; ring
  linarith

/-- **Positive drift preservation under truncation** (`Section 5.2 Remark`): symmetrically,
if $\mathbb{E}[X] > 0$ and $\mathbb{E}[e^{\lambda |X|}] < \infty$ for some $\lambda > 0$, then
for all sufficiently large truncation levels $M$, $\mathbb{E}[\varphi_M(X)] > 0$. -/
theorem exists_threshold_integral_truncateScore_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_int : Integrable X P)
    (hX_pos : 0 < ∫ ω, X ω ∂P) {lam : ℝ} (hlam : 0 < lam)
    (hexp : Integrable (fun ω ↦ Real.exp (lam * |X ω|)) P) :
    ∃ M₀ > 0, ∀ M ≥ M₀, 0 < ∫ ω, truncateScore M (X ω) ∂P := by
  have hneg_exp : Integrable (fun ω ↦ Real.exp (lam * |(-X) ω|)) P := by
    simpa only [Pi.neg_apply, abs_neg] using hexp
  have hneg_lt : ∫ ω, (-X) ω ∂P < 0 := by
    change ∫ ω, -X ω ∂P < 0
    rw [integral_neg]
    linarith
  obtain ⟨M₀, hM₀, hbound⟩ := exists_threshold_integral_truncateScore_lt_zero
    hX_meas.neg hX_int.neg hneg_lt hlam hneg_exp
  refine ⟨M₀, hM₀, fun M hM ↦ ?_⟩
  have hsymm : (fun ω ↦ truncateScore M ((-X) ω)) = fun ω ↦ -truncateScore M (X ω) := by
    ext ω
    simp only [Pi.neg_apply, truncateScore]
    rcases lt_or_ge (X ω) (-M) with h1 | h1
    · have h2 : M < -X ω := by linarith
      rw [min_eq_left h2.le, max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_left h1.le, neg_neg]
    · rcases le_or_gt (X ω) M with h2 | h2
      · rw [min_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_right h2, max_eq_right h1]
      · have h3 : -X ω < -M := by linarith
        rw [min_eq_right (by linarith), max_eq_left h3.le,
          min_eq_left h2.le, max_eq_right (by linarith)]
  have hb := hbound M hM
  rw [hsymm, integral_neg] at hb
  linarith

end DriftPreservation

end Papers.arxiv_2511_03953
