module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anh Duc Nguyen, Ilia Markov, Frank
   Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher,
   "Layer-wise Quantization for Quantized Optimistic Dual Averaging", arXiv:2505.14371 (v1),
   https://arxiv.org/abs/2505.14371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14371.AlternativeSchedule
public import Papers.arxiv_2505_14371.SequentialExecution

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Closed-Loop Execution, $L^2$ Martingale Vanishing, and A.S. Propagation under `(Alt)`

Sequential adapted closed-loop execution on `RunHistory` and `NodeBatch` for the alternative
adaptive learning-rate schedule in `arXiv:2505.14371v1`:

1. **Trajectory & prefix adaptation**: `altQodaFeedback`, `altQodaPrimalX`, `altQodaEta`,
   `altQodaGamma`, `altQodaMidpointX`, and `altQodaErgodicMidpoint`, together with prefix
   adaptation at $t - 2$ and $t - 1$.
2. **$L^2$ regularity & martingale orthogonality**: square-integrability under
   `IsRegularStageOracle`, zero expectation of adapted noise inner products and
   `altMartingaleCross` (`altQoda_adapted_uStep_integral_zero`,
   `altQoda_martingale_identities`), adapted orthogonality of
   $\gamma_t^2 \langle V_{t-1}, U_{t-1} \rangle$, and expected gap reduction
   (`altQoda_expected_restrictedGap_le`).
3. **Almost-sure boundedness propagation**: lifting `∀ s x, ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff`
   along `NodeBatch` and `RunHistory` via `Measure.ae_prod_mem_iff_ae_ae_mem`, plus uncompressed
   and layer-wise quantized oracle specializations.

## Source correspondence

- `asb_model.tex`: `\label{assumption:almostsure}`,
  `\label{relnoisealt}`.
- `appendix.tex`: `\label{lem:bound_on_sum_of_square_norms}`,
  `\label{lem:key_inequalities_relative}`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators RealInnerProductSpace Topology MeasureTheory Papers.arxiv_2505_14371
open MeasureTheory Filter
open Finset (Icc)
open Real (sqrt)

namespace Papers.arxiv_2505_14371

/-! ### 1. Closed-Loop `(Alt)` Trajectory and Prefix Adaptation -/

section AltTrajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ℕ → Type*} {K : ℕ}

/-- Sequential adapted $K$-node feedback trajectory on `RunHistory B n` under the alternative
learning-rate schedule. -/
def altQodaFeedback (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) :
    ∀ {n : ℕ}, RunHistory B n → ℕ → Fin K → E
  | 0, _, _, _ => 0
  | n + 1, ω, t, k =>
      let prev := altQodaFeedback X1 qHat oracle ω.1
      if t ≤ n then prev t k else if t = n + 1 then
        oracle n (odaMidpointX X1 (altGamma prev qHat)
          (altEta prev (altPrimalX X1 prev)) prev (n + 1)) ω.2 k
      else 0

/-- Recursive unfolding of `altQodaFeedback` at step `n + 1`. -/
lemma altQodaFeedback_succ (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E)
    {n : ℕ} (ω : RunHistory B (n + 1)) (t : ℕ) (k : Fin K) :
    altQodaFeedback X1 qHat oracle ω t k =
      let prev := altQodaFeedback X1 qHat oracle ω.1
      if t ≤ n then prev t k else if t = n + 1 then
        oracle n (odaMidpointX X1 (altGamma prev qHat)
          (altEta prev (altPrimalX X1 prev)) prev (n + 1)) ω.2 k
      else 0 := by unfold altQodaFeedback; rfl

/-- Initial zero-feedback convention for `altQodaFeedback` at $t = 0$. -/
@[simp] lemma altQodaFeedback_zero_step (X1 : E) (qHat : ℝ)
    (oracle : ∀ s : ℕ, E → B s → Fin K → E) :
    ∀ {n : ℕ} (ω : RunHistory B n) (k : Fin K), altQodaFeedback X1 qHat oracle ω 0 k = 0
  | 0, _, _ => by unfold altQodaFeedback; rfl
  | _ + 1, ω, k => by
      simp only [altQodaFeedback, Nat.zero_le, ↓reduceIte]
      exact altQodaFeedback_zero_step X1 qHat oracle ω.1 k

/-- Primal iterate sequence under closed-loop `(Alt)` feedback. -/
def altQodaPrimalX (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) {n : ℕ}
    (ω : RunHistory B n) (t : ℕ) : E :=
  altPrimalX X1 (altQodaFeedback X1 qHat oracle ω) t

/-- Definitional unfolding of `altQodaPrimalX`. -/
lemma altQodaPrimalX_def (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) {n : ℕ}
    (ω : RunHistory B n) (t : ℕ) :
    altQodaPrimalX X1 qHat oracle ω t = altPrimalX X1 (altQodaFeedback X1 qHat oracle ω) t := by
  unfold altQodaPrimalX; rfl

/-- Primary learning rate $\eta_t$ under closed-loop `(Alt)` feedback. -/
def altQodaEta (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) {n : ℕ}
    (ω : RunHistory B n) (t : ℕ) : ℝ :=
  altEta (altQodaFeedback X1 qHat oracle ω) (altQodaPrimalX X1 qHat oracle ω) t

/-- Extrapolation learning rate $\gamma_t$ under closed-loop `(Alt)` feedback. -/
def altQodaGamma (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) {n : ℕ}
    (ω : RunHistory B n) (t : ℕ) : ℝ :=
  altGamma (altQodaFeedback X1 qHat oracle ω) qHat t

/-- Extrapolated midpoint sequence $X_{t+1/2}$ under closed-loop `(Alt)` feedback. -/
def altQodaMidpointX (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) {n : ℕ}
    (ω : RunHistory B n) (t : ℕ) : E :=
  odaMidpointX X1 (altQodaGamma X1 qHat oracle ω) (altQodaEta X1 qHat oracle ω)
    (altQodaFeedback X1 qHat oracle ω) t

/-- Ergodic average midpoint output $\overline{X}_{T+1/2}(\omega)$ under closed-loop `(Alt)`. -/
def altQodaErgodicMidpoint (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E)
    (T : ℕ) (ω : RunHistory B T) : E :=
  ergodicMidpoint (altQodaMidpointX X1 qHat oracle ω) T

/-- Definitional unfolding of `altQodaEta`. -/
lemma altQodaEta_def (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) {n : ℕ}
    (ω : RunHistory B n) (t : ℕ) :
    altQodaEta X1 qHat oracle ω t =
      altEta (altQodaFeedback X1 qHat oracle ω) (altQodaPrimalX X1 qHat oracle ω) t := by
  unfold altQodaEta; rfl

/-- Definitional unfolding of `altQodaGamma`. -/
lemma altQodaGamma_def (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) {n : ℕ}
    (ω : RunHistory B n) (t : ℕ) :
    altQodaGamma X1 qHat oracle ω t = altGamma (altQodaFeedback X1 qHat oracle ω) qHat t := by
  unfold altQodaGamma; rfl

/-- Definitional unfolding of `altQodaMidpointX`. -/
lemma altQodaMidpointX_def (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) {n : ℕ}
    (ω : RunHistory B n) (t : ℕ) :
    altQodaMidpointX X1 qHat oracle ω t = odaMidpointX X1 (altQodaGamma X1 qHat oracle ω)
      (altQodaEta X1 qHat oracle ω) (altQodaFeedback X1 qHat oracle ω) t := by
  unfold altQodaMidpointX; rfl

/-- Definitional unfolding of `altQodaErgodicMidpoint`. -/
lemma altQodaErgodicMidpoint_def (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E)
    (T : ℕ) (ω : RunHistory B T) : altQodaErgodicMidpoint X1 qHat oracle T ω =
      ergodicMidpoint (altQodaMidpointX X1 qHat oracle ω) T := by
  unfold altQodaErgodicMidpoint; rfl

private lemma runPrefix_trans {r s T : ℕ} (hrs : r ≤ s) (hsT : s ≤ T) (ω : RunHistory B T) :
    runPrefix hrs (runPrefix hsT ω) = runPrefix (hrs.trans hsT) ω := by
  induction T with
  | zero =>
      obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hsT
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero (hrs.trans hsT); rfl
  | succ t ih =>
      by_cases hEq : s = t + 1
      · subst hEq; rw [runPrefix_rfl]
      · have hst : s ≤ t := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hsT hEq)
        rw [runPrefix_succ_of_le hst, runPrefix_succ_of_le (hrs.trans hst), ih hst ω.1]

/-- Prefix adaptation of `altQodaFeedback`: step $t \le m$ depends only on `runPrefix hm ω`. -/
lemma altQodaFeedback_eq_runPrefix (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) :
    ∀ {m n : ℕ} (hm : m ≤ n) {t : ℕ}, t ≤ m → ∀ (ω : RunHistory B n) (k : Fin K),
      altQodaFeedback X1 qHat oracle ω t k = altQodaFeedback X1 qHat oracle (runPrefix hm ω) t k
  | m, 0, hm, _, _, ω, _ => by obtain rfl := Nat.eq_zero_of_le_zero hm; rw [runPrefix_rfl]
  | m, n + 1, hm, t, ht, ω, k => by
      by_cases hEq : m = n + 1
      · subst hEq; rw [runPrefix_rfl]
      · have hle : m ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm hEq)
        simp only [altQodaFeedback, le_trans ht hle, ↓reduceIte, runPrefix_succ_of_le hle ω]
        exact altQodaFeedback_eq_runPrefix X1 qHat oracle hle ht ω.1 k

private lemma avgFeedback_congr' {V₁ V₂ : ℕ → Fin K → E} {s : ℕ} (h : ∀ k, V₁ s k = V₂ s k) :
    avgFeedback V₁ s = avgFeedback V₂ s := by simp only [avgFeedback_apply, h]

private lemma cumFeedbackSq_congr_upto {V₁ V₂ : ℕ → Fin K → E} {m : ℕ}
    (h : ∀ s ≤ m, ∀ k, V₁ s k = V₂ s k) : cumFeedbackSq V₁ m = cumFeedbackSq V₂ m := by
  simp only [cumFeedbackSq_def, ← avgFeedback_eq_nodeAvgVec]
  exact Finset.sum_congr rfl fun s hs ↦ by
    rw [avgFeedback_congr' (h s (Finset.mem_Icc.mp hs).2)]

private lemma altPrimalX_congr_upto (X1 : E) {V₁ V₂ : ℕ → Fin K → E} {m : ℕ}
    (h : ∀ s ≤ m, ∀ k, V₁ s k = V₂ s k) :
    ∀ t ≤ m + 1, altPrimalX X1 V₁ t = altPrimalX X1 V₂ t
  | 0, _ => by simp
  | 1, _ => by simp
  | k + 2, hk => by
      have ih : ∀ s ≤ k + 1, altPrimalX X1 V₁ s = altPrimalX X1 V₂ s := fun s hs ↦
        altPrimalX_congr_upto X1 h s (by omega)
      have hlam := cumFeedbackSq_congr_upto (m := k) fun s hs j ↦ h s (by omega) j
      have hY : odaDualY V₁ (k + 2) = odaDualY V₂ (k + 2) := by
        rw [odaDualY_def, odaDualY_def]; congr 1
        exact Finset.sum_congr rfl fun s hs ↦
          avgFeedback_congr' (h s (by have := (Finset.mem_Icc.mp hs).2; omega))
      have hmu : cumDiffSq (altPrimalX X1 V₁) k = cumDiffSq (altPrimalX X1 V₂) k := by
        simp only [cumDiffSq_def]
        exact Finset.sum_congr rfl fun s hs ↦ by
          have := (Finset.mem_Icc.mp hs).2; rw [ih s (by omega), ih (s + 1) (by omega)]
      rw [altPrimalX_eq_odaPrimalX, altPrimalX_eq_odaPrimalX, odaPrimalX_def, odaPrimalX_def,
        altEta_def, altEta_def, Nat.add_sub_cancel, hlam, hmu, hY]

private lemma altGamma_congr_upto {V₁ V₂ : ℕ → Fin K → E} (qHat : ℝ) {m t : ℕ} (ht : t - 2 ≤ m)
    (h : ∀ s ≤ m, ∀ k, V₁ s k = V₂ s k) : altGamma V₁ qHat t = altGamma V₂ qHat t := by
  simp only [altGamma_def, cumFeedbackSq_congr_upto fun s hs j ↦ h s (le_trans hs ht) j]

private lemma altEta_congr_upto (X1 : E) {V₁ V₂ : ℕ → Fin K → E} {m t : ℕ} (ht : t - 2 ≤ m)
    (h : ∀ s ≤ m, ∀ k, V₁ s k = V₂ s k) :
    altEta V₁ (altPrimalX X1 V₁) t = altEta V₂ (altPrimalX X1 V₂) t := by
  simp only [altEta_def, cumFeedbackSq_congr_upto fun s hs j ↦ h s (le_trans hs ht) j,
    cumDiffSq_def]
  suffices hmu :
      (∑ s ∈ Icc 1 (t - 2), ‖altPrimalX X1 V₁ s - altPrimalX X1 V₁ (s + 1)‖ ^ 2) =
        ∑ s ∈ Icc 1 (t - 2), ‖altPrimalX X1 V₂ s - altPrimalX X1 V₂ (s + 1)‖ ^ 2 by rw [hmu]
  exact Finset.sum_congr rfl fun s hs ↦ by
    have := (Finset.mem_Icc.mp hs).2
    rw [altPrimalX_congr_upto X1 h s (by omega), altPrimalX_congr_upto X1 h (s + 1) (by omega)]

private lemma altMidpointX_congr_upto (X1 : E) (qHat : ℝ) {V₁ V₂ : ℕ → Fin K → E} {m t : ℕ}
    (ht : t ≤ m + 1) (h : ∀ s ≤ m, ∀ k, V₁ s k = V₂ s k) :
    odaMidpointX X1 (altGamma V₁ qHat) (altEta V₁ (altPrimalX X1 V₁)) V₁ t =
      odaMidpointX X1 (altGamma V₂ qHat) (altEta V₂ (altPrimalX X1 V₂)) V₂ t := by
  rw [odaMidpointX_def, odaMidpointX_def, ← altPrimalX_eq_odaPrimalX,
    ← altPrimalX_eq_odaPrimalX, altPrimalX_congr_upto X1 h t ht,
    altGamma_congr_upto qHat (by omega) h, avgFeedback_congr' (s := t - 1) (h (t - 1) (by omega))]

/-- Prefix adaptation of `altQodaPrimalX`: step $t \le m + 1$ depends only on `runPrefix hm ω`. -/
lemma altQodaPrimalX_eq_runPrefix (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E)
    {m n : ℕ} (hm : m ≤ n) {t : ℕ} (ht : t ≤ m + 1) (ω : RunHistory B n) :
    altQodaPrimalX X1 qHat oracle ω t = altQodaPrimalX X1 qHat oracle (runPrefix hm ω) t :=
  altPrimalX_congr_upto X1 (fun _ hr k ↦ altQodaFeedback_eq_runPrefix X1 qHat oracle hm hr ω k)
    t ht

/-- Prefix adaptation of `altQodaGamma`: step $t$ with $t - 2 \le m$ depends only on `runPrefix`. -/
lemma altQodaGamma_eq_runPrefix (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E)
    {m n : ℕ} (hm : m ≤ n) {t : ℕ} (ht : t - 2 ≤ m) (ω : RunHistory B n) :
    altQodaGamma X1 qHat oracle ω t = altQodaGamma X1 qHat oracle (runPrefix hm ω) t :=
  altGamma_congr_upto qHat ht fun _ hr k ↦ altQodaFeedback_eq_runPrefix X1 qHat oracle hm hr ω k

/-- Prefix adaptation of `altQodaEta`: step $t$ with $t - 2 \le m$ depends only on `runPrefix`. -/
lemma altQodaEta_eq_runPrefix (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E)
    {m n : ℕ} (hm : m ≤ n) {t : ℕ} (ht : t - 2 ≤ m) (ω : RunHistory B n) :
    altQodaEta X1 qHat oracle ω t = altQodaEta X1 qHat oracle (runPrefix hm ω) t :=
  altEta_congr_upto X1 ht fun _ hr k ↦ altQodaFeedback_eq_runPrefix X1 qHat oracle hm hr ω k

/-- Prefix adaptation of `altQodaMidpointX`: step $t \le m + 1$ depends only on `runPrefix`. -/
lemma altQodaMidpointX_eq_runPrefix (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E)
    {m n : ℕ} (hm : m ≤ n) {t : ℕ} (ht : t ≤ m + 1) (ω : RunHistory B n) :
    altQodaMidpointX X1 qHat oracle ω t = altQodaMidpointX X1 qHat oracle (runPrefix hm ω) t :=
  altMidpointX_congr_upto X1 qHat ht
    fun _ hr k ↦ altQodaFeedback_eq_runPrefix X1 qHat oracle hm hr ω k

/-- Pointwise closed-loop `(Alt)` oracle equation on `RunHistory B T`. -/
theorem altQodaFeedback_succ_eq_oracle (X1 : E) (qHat : ℝ)
    (oracle : ∀ s : ℕ, E → B s → Fin K → E) {s T : ℕ} (hlt : s < T) (ω : RunHistory B T)
    (k : Fin K) :
    altQodaFeedback X1 qHat oracle ω (s + 1) k =
      oracle s (altQodaMidpointX X1 qHat oracle ω (s + 1)) (runStep hlt ω) k := by
  have hm := altQodaMidpointX_eq_runPrefix X1 qHat oracle (Nat.le_of_lt hlt) le_rfl ω
  rw [altQodaFeedback_eq_runPrefix X1 qHat oracle (Nat.succ_le_of_lt hlt) le_rfl ω k,
    altQodaFeedback_succ]
  simp only [Nat.not_succ_le_self, ↓reduceIte]
  have hp1 : (runPrefix (Nat.succ_le_of_lt hlt) ω).1 = runPrefix (Nat.le_of_lt hlt) ω :=
    runPrefix_succ_fst hlt ω
  have hp2 : (runPrefix (Nat.succ_le_of_lt hlt) ω).2 = runStep hlt ω := (runStep_def hlt ω).symm
  have hPr : altQodaPrimalX X1 qHat oracle (runPrefix (Nat.le_of_lt hlt) ω) =
      altPrimalX X1 (altQodaFeedback X1 qHat oracle (runPrefix (Nat.le_of_lt hlt) ω)) :=
    funext fun r ↦ altQodaPrimalX_def _ _ _ _ r
  have hGam : altQodaGamma X1 qHat oracle (runPrefix (Nat.le_of_lt hlt) ω) =
      altGamma (altQodaFeedback X1 qHat oracle (runPrefix (Nat.le_of_lt hlt) ω)) qHat :=
    funext fun r ↦ altQodaGamma_def _ _ _ _ r
  have hEta : altQodaEta X1 qHat oracle (runPrefix (Nat.le_of_lt hlt) ω) =
      altEta (altQodaFeedback X1 qHat oracle (runPrefix (Nat.le_of_lt hlt) ω))
        (altPrimalX X1 (altQodaFeedback X1 qHat oracle (runPrefix (Nat.le_of_lt hlt) ω))) :=
    funext fun r ↦ by rw [altQodaEta_def, hPr]
  rw [hp1, hp2, hm, altQodaMidpointX_def, hGam, hEta]

end AltTrajectory

/-- Lifting almost-sure sample bounds across `nodeBatchMeasure μ₀ K`. -/
lemma ae_nodeBatchMeasure_forall {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    {K : ℕ} {P : Ω₀ → Prop} (hP : ∀ᵐ ω₀ ∂μ₀, P ω₀) :
    ∀ᵐ ωs : NodeBatch Ω₀ K ∂nodeBatchMeasure μ₀ K, ∀ k : Fin K, P (nodeSample ωs k) := by
  induction K with
  | zero => exact ae_of_all _ fun _ k ↦ k.elim0
  | succ m ih =>
      rw [ae_all_iff]; refine Fin.lastCases ?_ (fun j ↦ ?_)
      · change ∀ᵐ x : NodeBatch Ω₀ m × Ω₀ ∂(nodeBatchMeasure μ₀ m).prod μ₀,
          P (Fin.lastCases x.2 (nodeSample x.1) (Fin.last m))
        simp only [Fin.lastCases_last]
        exact (Measure.quasiMeasurePreserving_snd (μ := nodeBatchMeasure μ₀ m) (ν := μ₀)).ae hP
      · have hj : ∀ᵐ ωs : NodeBatch Ω₀ m ∂nodeBatchMeasure μ₀ m, P (nodeSample ωs j) := by
          filter_upwards [ih] with ωs hω; exact hω j
        change ∀ᵐ x : NodeBatch Ω₀ m × Ω₀ ∂(nodeBatchMeasure μ₀ m).prod μ₀,
          P (Fin.lastCases x.2 (nodeSample x.1) j.castSucc)
        simp only [Fin.lastCases_castSucc]
        exact (Measure.quasiMeasurePreserving_fst (μ := nodeBatchMeasure μ₀ m) (ν := μ₀)).ae hj

/-! ### 2. Square-Integrability, Martingale Vanishing, and A.S. Boundedness Propagation -/

section BoundedStageExecution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma iAdd {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f g : α → F} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg

private lemma iSum {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] (μ : Measure α)
    (s : Finset ι) {f : ι → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact iAdd (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intSum {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure α) (s : Finset ι) {f : ι → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hs := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s)) (iSum μ s hs), ih hs]

private def SmSq' {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] (μ : Measure α)
    (f : α → F) : Prop := StronglyMeasurable f ∧ Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ

private lemma int_of_smSq' {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → F} (hf : SmSq' μ f) : Integrable f μ :=
  (iAdd (integrable_const (1 : ℝ)) hf.2).mono' hf.1.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by linarith [sq_nonneg (‖f ω‖ - 1 / 2)])

private lemma int_inner_sq' {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure α} {f g : α → F} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ)
    (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) : Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ := by
  refine ((iAdd hf2 hg2).div_const 2).mono'
    (continuous_inner.comp_stronglyMeasurable (hf.prodMk hg)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  change ‖⟪f ω, g ω⟫‖ ≤ (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) / 2; rw [Real.norm_eq_abs]
  linarith [abs_real_inner_le_norm (f ω) (g ω), sq_nonneg (‖f ω‖ - ‖g ω‖)]

private lemma smSq_add' {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f g : α → F} (hf : SmSq' μ f) (hg : SmSq' μ g) : SmSq' μ (fun ω ↦ f ω + g ω) := by
  have hsm := continuous_add.comp_stronglyMeasurable (hf.1.prodMk hg.1)
  refine ⟨hsm, ((iAdd hf.2 hg.2).const_mul 2).mono'
    (hsm.norm.measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)⟩
  change ‖‖f ω + g ω‖ ^ 2‖ ≤ 2 * (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f ω) (g ω)) 2,
    sq_nonneg (‖f ω‖ - ‖g ω‖)]

private lemma smSq_sub' {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f g : α → F} (hf : SmSq' μ f) (hg : SmSq' μ g) : SmSq' μ (fun ω ↦ f ω - g ω) := by
  simpa only [sub_eq_add_neg] using smSq_add' hf ⟨continuous_neg.comp_stronglyMeasurable hg.1,
    by simpa only [norm_neg] using hg.2⟩

private lemma smSq_sum' {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    (s : Finset ι) {f : ι → α → F} (hf : ∀ i ∈ s, SmSq' μ (f i)) :
    SmSq' μ (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨stronglyMeasurable_const, by simp⟩
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact smSq_add' (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [CompleteSpace E] in
private lemma smSq_smul' {α : Type*} [MeasurableSpace α] {μ : Measure α} {η : α → ℝ} {C : ℝ}
    (hη : Measurable η) (hC : ∀ ω, |η ω| ≤ C) {f : α → E} (hf : SmSq' μ f) :
    SmSq' μ (fun ω ↦ η ω • f ω) := by
  have hsm := hη.stronglyMeasurable.smul hf.1
  refine ⟨hsm, (hf.2.const_mul (C ^ 2)).mono' (hsm.norm.measurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)⟩
  change ‖‖η ω • f ω‖ ^ 2‖ ≤ C ^ 2 * ‖f ω‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2) (sq_nonneg _)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma smSq_lip {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {A : E → E} {L : ℝ} (hL : IsLipschitzOperator L A) {f : α → E}
    (hf : SmSq' μ f) : SmSq' μ (fun ω ↦ A (f ω)) := by
  have hsm := hL.continuous.comp_stronglyMeasurable hf.1
  refine ⟨hsm, ((hf.2.const_mul (2 * L ^ 2)).add (integrable_const (2 * ‖A 0‖ ^ 2))).mono'
    (hsm.norm.measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)⟩
  change ‖‖A (f ω)‖ ^ 2‖ ≤ 2 * L ^ 2 * ‖f ω‖ ^ 2 + 2 * ‖A 0‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : ‖A (f ω)‖ ≤ ‖A (f ω) - A 0‖ + ‖A 0‖ := by
    calc ‖A (f ω)‖ = ‖(A (f ω) - A 0) + A 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖A (f ω) - A 0‖ - ‖A 0‖),
    show ‖A (f ω) - A 0‖ ^ 2 ≤ L ^ 2 * ‖f ω‖ ^ 2 by simpa using hL.norm_sub_sq_le (f ω) 0]

private structure AltCtx (E Ω₀ : Type*) where
  (K : ℕ) (X1 : E) (qHat : ℝ) (A : E → E) (G : ℕ → E → Ω₀ → E)

section AltExecutionCore

variable [SecondCountableTopology E] {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
  [IsProbabilityMeasure μ₀]

private abbrev AltCtx.Hist (P : AltCtx E Ω₀) (n : ℕ) := RunHistory (fun _ ↦ NodeBatch Ω₀ P.K) n
private abbrev AltCtx.meas (P : AltCtx E Ω₀) (μ₀ : Measure Ω₀) (n : ℕ) :=
  runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ P.K) n
private abbrev AltCtx.pref (P : AltCtx E Ω₀) {s n : ℕ} (h : s ≤ n) :=
  runPrefix (B := fun _ ↦ NodeBatch Ω₀ P.K) h
private abbrev AltCtx.vhat (P : AltCtx E Ω₀) {n : ℕ} (ω : P.Hist n) :=
  altQodaFeedback P.X1 P.qHat (stageBatchOracle P.K P.G) ω
private abbrev AltCtx.primal (P : AltCtx E Ω₀) {n : ℕ} (ω : P.Hist n) :=
  altQodaPrimalX P.X1 P.qHat (stageBatchOracle P.K P.G) ω
private abbrev AltCtx.eta (P : AltCtx E Ω₀) {n : ℕ} (ω : P.Hist n) :=
  altQodaEta P.X1 P.qHat (stageBatchOracle P.K P.G) ω
private abbrev AltCtx.gamma (P : AltCtx E Ω₀) {n : ℕ} (ω : P.Hist n) :=
  altQodaGamma P.X1 P.qHat (stageBatchOracle P.K P.G) ω
private abbrev AltCtx.xhalf (P : AltCtx E Ω₀) {n : ℕ} (ω : P.Hist n) :=
  altQodaMidpointX P.X1 P.qHat (stageBatchOracle P.K P.G) ω
private abbrev AltCtx.uStep (P : AltCtx E Ω₀) {n : ℕ} (ω : P.Hist n) (t : ℕ) :=
  avgFeedback (P.vhat ω) t - P.A (P.xhalf ω t)
private abbrev AltCtx.midStep (P : AltCtx E Ω₀) (s : ℕ) (h : P.Hist s) := P.xhalf h (s + 1)
private abbrev AltCtx.ergodic (P : AltCtx E Ω₀) (T : ℕ) (ω : P.Hist T) :=
  altQodaErgodicMidpoint P.X1 P.qHat (stageBatchOracle P.K P.G) T ω
private def AltCtx.Valid (P : AltCtx E Ω₀) (μ₀ : Measure Ω₀) (L : ℝ) : Prop :=
  P.qHat ≤ 1 / 2 ∧ IsLipschitzOperator L P.A ∧ IsRegularStageOracle μ₀ P.A P.G

omit [SecondCountableTopology E] [CompleteSpace E] in
private lemma alt_smSq_from_prev {P : AltCtx E Ω₀} (hq : P.qHat ≤ 1 / 2) {n m : ℕ}
    (hV : ∀ s ≤ m, ∀ k, SmSq' (P.meas μ₀ n) (fun ω : P.Hist n ↦ P.vhat ω s k)) :
    (∀ s ≤ m, SmSq' (P.meas μ₀ n) (fun ω : P.Hist n ↦ avgFeedback (P.vhat ω) s)) ∧
    (∀ t ≤ m + 1, SmSq' (P.meas μ₀ n) (fun ω : P.Hist n ↦ P.primal ω t) ∧
      Measurable (fun ω : P.Hist n ↦ P.eta ω t) ∧
      Measurable (fun ω : P.Hist n ↦ P.gamma ω t) ∧
      SmSq' (P.meas μ₀ n) (fun ω : P.Hist n ↦ P.xhalf ω t)) ∧
    (∀ t, t - 2 ≤ m →
      Measurable (fun ω : P.Hist n ↦ P.eta ω t) ∧
      Measurable (fun ω : P.Hist n ↦ P.gamma ω t)) := by
  have havg : ∀ s ≤ m, SmSq' (P.meas μ₀ n) (fun ω : P.Hist n ↦ avgFeedback (P.vhat ω) s) :=
    fun s hs ↦ by
      simpa only [avgFeedback_apply] using smSq_smul' (C := 1 / (P.K : ℝ)) measurable_const
        (fun _ ↦ by rw [abs_of_nonneg (by positivity)]) (smSq_sum' Finset.univ fun k _ ↦ hV s hs k)
  have hPr_fn : ∀ ω : P.Hist n, P.primal ω = altPrimalX P.X1 (P.vhat ω) :=
    fun ω ↦ funext fun s ↦ altQodaPrimalX_def _ _ _ ω s
  have hpr : ∀ t ≤ m + 1, SmSq' (P.meas μ₀ n) (fun ω : P.Hist n ↦ P.primal ω t) ∧
      Measurable (fun ω : P.Hist n ↦ P.eta ω t) := by
    intro t; induction t using Nat.strong_induction_on with | ind t ih =>
    intro ht; match t with
    | 0 =>
        rw [show (fun ω : P.Hist n ↦ P.primal ω 0) = fun _ ↦ P.X1 from
          funext fun ω ↦ by simp [AltCtx.primal, altQodaPrimalX_def]]
        exact ⟨⟨stronglyMeasurable_const, integrable_const _⟩,
          by simp [AltCtx.eta, altQodaEta_def, altEta_eq_one_of_le_two]⟩
    | 1 =>
        rw [show (fun ω : P.Hist n ↦ P.primal ω 1) = fun _ ↦ P.X1 from
          funext fun ω ↦ by simp [AltCtx.primal, altQodaPrimalX_def]]
        exact ⟨⟨stronglyMeasurable_const, integrable_const _⟩,
          by simp [AltCtx.eta, altQodaEta_def, altEta_one]⟩
    | k + 2 =>
        have hsum_lam : Measurable fun ω : P.Hist n ↦ cumFeedbackSq (P.vhat ω) k := by
          simp_rw [cumFeedbackSq_def, ← avgFeedback_eq_nodeAvgVec]
          exact Finset.measurable_sum (Icc 1 k) fun s hs ↦
            (havg s (by have := (Finset.mem_Icc.mp hs).2; omega)).1.norm.measurable.pow_const 2
        have hsum_mu : Measurable fun ω : P.Hist n ↦ cumDiffSq (P.primal ω) k := by
          simp_rw [cumDiffSq_def]
          exact Finset.measurable_sum (Icc 1 k) fun s hs ↦ by
            have := (Finset.mem_Icc.mp hs).2
            exact ((ih s (by omega) (by omega)).1.1.sub
              (ih (s + 1) (by omega) (by omega)).1.1).norm.measurable.pow_const 2
        have hη : Measurable fun ω : P.Hist n ↦ P.eta ω (k + 2) := by
          simp_rw [AltCtx.eta, altQodaEta_def, altEta_def, Nat.add_sub_cancel]
          exact measurable_const.div ((measurable_const.add hsum_lam).add hsum_mu).sqrt
        have hY : SmSq' (P.meas μ₀ n) fun ω : P.Hist n ↦ odaDualY (P.vhat ω) (k + 2) := by
          simp_rw [odaDualY_def]
          have hs := smSq_sum' (Icc 1 (k + 2 - 1)) fun s hs ↦
            havg s (by have := (Finset.mem_Icc.mp hs).2; omega)
          exact ⟨continuous_neg.comp_stronglyMeasurable hs.1, by simpa only [norm_neg] using hs.2⟩
        have hPr : (fun ω : P.Hist n ↦ P.primal ω (k + 2)) =
            fun ω ↦ P.X1 + P.eta ω (k + 2) • odaDualY (P.vhat ω) (k + 2) := funext fun ω ↦ by
          dsimp only [AltCtx.primal, AltCtx.eta]
          rw [altQodaPrimalX_def, altPrimalX_eq_odaPrimalX, odaPrimalX_def, altQodaEta_def]
          exact congrArg (fun f ↦ P.X1 + altEta (P.vhat ω) f (k + 2) • odaDualY (P.vhat ω) (k + 2))
            (hPr_fn ω).symm
        rw [hPr]; refine ⟨smSq_add' ⟨stronglyMeasurable_const, integrable_const _⟩
          (smSq_smul' hη (fun ω ↦ by
            rw [AltCtx.eta, altQodaEta_def, abs_of_nonneg (altEta_pos _ _ _).le]
            exact altEta_le_one _ _ _) hY), hη⟩
  have hη_gen : ∀ t, t - 2 ≤ m → Measurable fun ω : P.Hist n ↦ P.eta ω t := fun t ht ↦ by
    match t with
    | 0 => simp [AltCtx.eta, altQodaEta_def, altEta_eq_one_of_le_two]
    | 1 => simp [AltCtx.eta, altQodaEta_def, altEta_one]
    | k + 2 =>
        have hsum_lam : Measurable fun ω : P.Hist n ↦ cumFeedbackSq (P.vhat ω) k := by
          simp_rw [cumFeedbackSq_def, ← avgFeedback_eq_nodeAvgVec]
          exact Finset.measurable_sum (Icc 1 k) fun s hs ↦
            (havg s (by have := (Finset.mem_Icc.mp hs).2; omega)).1.norm.measurable.pow_const 2
        have hsum_mu : Measurable fun ω : P.Hist n ↦ cumDiffSq (P.primal ω) k := by
          simp_rw [cumDiffSq_def]
          exact Finset.measurable_sum (Icc 1 k) fun s hs ↦
            ((hpr s (by have := (Finset.mem_Icc.mp hs).2; omega)).1.1.sub
              (hpr (s + 1) (by have := (Finset.mem_Icc.mp hs).2; omega)).1.1
              ).norm.measurable.pow_const 2
        simp_rw [AltCtx.eta, altQodaEta_def, altEta_def, Nat.add_sub_cancel]
        exact measurable_const.div ((measurable_const.add hsum_lam).add hsum_mu).sqrt
  have hγ_gen : ∀ t, t - 2 ≤ m → Measurable fun ω : P.Hist n ↦ P.gamma ω t := fun t ht ↦ by
    simp_rw [AltCtx.gamma, altQodaGamma_def, altGamma_def, cumFeedbackSq_def,
      ← avgFeedback_eq_nodeAvgVec]
    exact measurable_const.div ((measurable_const.add (Finset.measurable_sum (Icc 1 (t - 2))
      fun s hs ↦ (havg s (by have := (Finset.mem_Icc.mp hs).2; omega)).1.norm.measurable.pow_const
        2)).pow_const _)
  refine ⟨havg, (fun t ht ↦ ?_), fun t ht ↦ ⟨hη_gen t ht, hγ_gen t ht⟩⟩
  have hγ : Measurable fun ω : P.Hist n ↦ P.gamma ω t := hγ_gen t (by omega)
  have hXh : (fun ω : P.Hist n ↦ P.xhalf ω t) = fun ω ↦
      P.primal ω t - P.gamma ω t • avgFeedback (P.vhat ω) (t - 1) := funext fun ω ↦ by
    have hη_eq : altQodaEta P.X1 P.qHat (stageBatchOracle P.K P.G) ω =
        altEta (P.vhat ω) (altPrimalX P.X1 (P.vhat ω)) := funext fun s ↦ by
      rw [altQodaEta_def]; exact congrArg (altEta (P.vhat ω) · s) (hPr_fn ω)
    dsimp only [AltCtx.xhalf, AltCtx.primal, AltCtx.gamma]
    rw [altQodaMidpointX_def, odaMidpointX_def, hη_eq, ← altPrimalX_eq_odaPrimalX,
      altQodaPrimalX_def, altQodaGamma_def]
  refine ⟨(hpr t ht).1, (hpr t ht).2, hγ, ?_⟩
  rw [hXh]; exact smSq_sub' (hpr t ht).1 (smSq_smul' hγ (fun ω ↦ by
    rw [AltCtx.gamma, altQodaGamma_def, abs_of_nonneg (altGamma_pos _ _ _).le]
    exact altGamma_le_one _ hq _) (havg (t - 1) (by omega)))

omit [SecondCountableTopology E] [CompleteSpace E] in
private lemma alt_smSq_G_prod {P : AltCtx E Ω₀} {L : ℝ} (hP : P.Valid μ₀ L) (s : ℕ)
    {xStep : P.Hist s → E} (hx : SmSq' (P.meas μ₀ s) xStep) (k : Fin P.K) :
    SmSq' ((P.meas μ₀ s).prod (nodeBatchMeasure μ₀ P.K))
      (fun hb : P.Hist s × NodeBatch Ω₀ P.K ↦ P.G s (xStep hb.1) (nodeSample hb.2 k)) := by
  let f : P.Hist s × NodeBatch Ω₀ P.K → E := fun hb ↦ P.G s (xStep hb.1) (nodeSample hb.2 k)
  have hf_sm : StronglyMeasurable f := hP.2.2.1 s (hx.1.comp_measurable measurable_fst)
    ((measurable_nodeSample k).comp measurable_snd)
  have hg_sm := (hf_sm.norm.measurable.pow_const 2).stronglyMeasurable
  have hA2 := (smSq_lip hP.2.1 hx).2
  rcases hP.2.2.2.1 s with ⟨C₁, C₂, _, _, hgr⟩
  refine ⟨hf_sm, (integrable_prod_iff hg_sm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun h ↦ integrable_comp_nodeSample μ₀ k (hgr (xStep h)).1,
      (iAdd (hA2.const_mul C₁) (integrable_const C₂)).mono'
        hg_sm.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun h ↦ ?_)⟩⟩
  change ‖∫ b, ‖‖f (h, b)‖ ^ 2‖ ∂nodeBatchMeasure μ₀ P.K‖ ≤ C₁ * ‖P.A (xStep h)‖ ^ 2 + C₂
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    integral_congr_ae (Eventually.of_forall fun b ↦ by
      change ‖‖P.G s (xStep h) (nodeSample b k)‖ ^ 2‖ = ‖P.G s (xStep h) (nodeSample b k)‖ ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]),
    integral_comp_nodeSample μ₀ k (hgr (xStep h)).1]
  exact (hgr (xStep h)).2

omit [SecondCountableTopology E] [CompleteSpace E] in
private theorem AltCtx.vhat_smSq (P : AltCtx E Ω₀) {L : ℝ} (hP : P.Valid μ₀ L) :
    ∀ (n t : ℕ) (k : Fin P.K), SmSq' (P.meas μ₀ n) (fun ω : P.Hist n ↦ P.vhat ω t k)
  | 0, _, _ => ⟨stronglyMeasurable_const, by simp [AltCtx.vhat, altQodaFeedback]⟩
  | n + 1, t, k => by
      have ih := P.vhat_smSq hP n; by_cases htn : t ≤ n
      · have hr : (fun ω : P.Hist (n + 1) ↦ P.vhat ω t k) =
            fun ω : P.Hist n × NodeBatch Ω₀ P.K ↦ P.vhat ω.1 t k := by
          ext ω; simp [AltCtx.vhat, altQodaFeedback_succ, htn]
        rw [hr]; exact ⟨(ih t k).1.comp_measurable measurable_fst, (ih t k).2.comp_fst _⟩
      · by_cases ht_eq : t = n + 1
        · subst ht_eq
          have hxS := (alt_smSq_from_prev hP.1 fun s _ j ↦ ih s j).2.1 (n + 1) le_rfl
          have hr : (fun ω : P.Hist (n + 1) ↦ P.vhat ω (n + 1) k) =
              fun ω : P.Hist (n + 1) ↦ P.G n (P.midStep n ω.1) (nodeSample ω.2 k) := by
            ext ω
            have hPr : altQodaPrimalX P.X1 P.qHat (stageBatchOracle P.K P.G) ω.1 =
                altPrimalX P.X1 (altQodaFeedback P.X1 P.qHat (stageBatchOracle P.K P.G) ω.1) :=
              funext fun s ↦ altQodaPrimalX_def _ _ _ ω.1 s
            have hGam : altQodaGamma P.X1 P.qHat (stageBatchOracle P.K P.G) ω.1 =
                altGamma (altQodaFeedback P.X1 P.qHat (stageBatchOracle P.K P.G) ω.1) P.qHat :=
              funext fun r ↦ altQodaGamma_def _ _ _ _ r
            have hEta : altQodaEta P.X1 P.qHat (stageBatchOracle P.K P.G) ω.1 =
                altEta (altQodaFeedback P.X1 P.qHat (stageBatchOracle P.K P.G) ω.1)
                  (altPrimalX P.X1 (altQodaFeedback P.X1 P.qHat (stageBatchOracle P.K P.G) ω.1)) :=
              funext fun r ↦ by rw [altQodaEta_def, hPr]
            dsimp only [AltCtx.vhat]
            rw [altQodaFeedback_succ (n := n) _ _ _ ω]
            simp only [Nat.not_succ_le_self, ↓reduceIte]
            dsimp only [AltCtx.midStep, AltCtx.xhalf]
            rw [← hGam, ← hEta, ← altQodaMidpointX_def]; rfl
          rw [hr]
          exact alt_smSq_G_prod hP n hxS.2.2.2 k
        · have hr : (fun ω : P.Hist (n + 1) ↦ P.vhat ω t k) = fun _ ↦ 0 := by
            ext ω; simp [AltCtx.vhat, altQodaFeedback_succ, htn, ht_eq]
          rw [hr]; exact ⟨stronglyMeasurable_const, by simp⟩

omit [SecondCountableTopology E] [CompleteSpace E] in
private lemma AltCtx.all_smSq (P : AltCtx E Ω₀) {L : ℝ} (hP : P.Valid μ₀ L) (n : ℕ) :
    (∀ s ≤ n, SmSq' (P.meas μ₀ n) (fun ω : P.Hist n ↦ avgFeedback (P.vhat ω) s)) ∧
    (∀ t ≤ n + 1, SmSq' (P.meas μ₀ n) (fun ω : P.Hist n ↦ P.primal ω t) ∧
      Measurable (fun ω : P.Hist n ↦ P.eta ω t) ∧
      Measurable (fun ω : P.Hist n ↦ P.gamma ω t) ∧
      SmSq' (P.meas μ₀ n) (fun ω : P.Hist n ↦ P.xhalf ω t)) ∧
    (∀ t, t - 2 ≤ n →
      Measurable (fun ω : P.Hist n ↦ P.eta ω t) ∧
      Measurable (fun ω : P.Hist n ↦ P.gamma ω t)) :=
  alt_smSq_from_prev hP.1 fun s _ k ↦ P.vhat_smSq hP n s k

omit [SecondCountableTopology E] in
private lemma AltCtx.step_props (P : AltCtx E Ω₀) {L : ℝ} (hP : P.Valid μ₀ L) (hK : 1 ≤ P.K)
    {s T : ℕ} (hlt : s < T) :
    let μT := P.meas μ₀ T
    SmSq' μT (fun ω : P.Hist T ↦ P.uStep ω (s + 1)) ∧
      Integrable (fun ω : P.Hist T ↦ ‖avgFeedback (P.vhat ω) (s + 1)‖ ^ 2) μT ∧
      Integrable (fun ω : P.Hist T ↦ ‖P.A (P.xhalf ω (s + 1))‖ ^ 2) μT ∧
      (∀ (W : P.Hist s → E), SmSq' (P.meas μ₀ s) W →
        (∫ ω, ⟪W (P.pref (Nat.le_of_lt hlt) ω), P.uStep ω (s + 1)⟫ ∂μT) = 0) ∧
      (∀ (γs : P.Hist s → ℝ), Measurable γs → (∀ h, |γs h| ≤ 1) →
        (∫ ω, ‖avgFeedback (P.vhat ω) (s + 1)‖ ^ 2 * γs (P.pref (Nat.le_of_lt hlt) ω) ∂μT) =
          (∫ ω, ‖P.A (P.xhalf ω (s + 1))‖ ^ 2 * γs (P.pref (Nat.le_of_lt hlt) ω) ∂μT) +
            (∫ ω, ‖P.uStep ω (s + 1)‖ ^ 2 * γs (P.pref (Nat.le_of_lt hlt) ω) ∂μT) ∧
        (∀ {c₁ c₂ : ℝ}, (∀ h : P.Hist s,
            (∫ ω₀, ‖P.G s (P.midStep s h) ω₀ - P.A (P.midStep s h)‖ ^ 2 ∂μ₀) ≤
              c₁ * ‖P.A (P.midStep s h)‖ ^ 2 + c₂) →
          (∀ h, 0 ≤ γs h) →
          (∫ ω, ‖P.uStep ω (s + 1)‖ ^ 2 * γs (P.pref (Nat.le_of_lt hlt) ω) ∂μT) ≤
            (c₁ / (P.K : ℝ)) *
              (∫ ω, ‖P.A (P.xhalf ω (s + 1))‖ ^ 2 * γs (P.pref (Nat.le_of_lt hlt) ω) ∂μT) +
              (c₂ / (P.K : ℝ)) * ∫ ω, γs (P.pref (Nat.le_of_lt hlt) ω) ∂μT)) := by
  intro μT; let B : ℕ → Type _ := fun _ ↦ NodeBatch Ω₀ P.K
  let ν : ∀ r : ℕ, Measure (B r) := fun _ ↦ nodeBatchMeasure μ₀ P.K
  let rP := P.pref (Nat.le_of_lt hlt); let hg := hP.2.2.2.2 s
  let uB : P.Hist s → B s → E := fun h b ↦
    (1 / (P.K : ℝ)) • ∑ k : Fin P.K, (P.G s (P.midStep s h) (nodeSample b k) - P.A (P.midStep s h))
  have hK_pos : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_avg : ∀ x : E, (1 / (P.K : ℝ)) • ∑ _ : Fin P.K, P.A x = P.A x := fun x ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, one_div_mul_cancel hK_pos.ne', one_smul]
  have hXh : ∀ ω : P.Hist T, P.xhalf ω (s + 1) = P.midStep s (rP ω) := fun ω ↦
    altQodaMidpointX_eq_runPrefix P.X1 P.qHat (stageBatchOracle P.K P.G)
      (Nat.le_of_lt hlt) le_rfl ω
  have huEq : ∀ ω : P.Hist T, P.uStep ω (s + 1) = uB (rP ω) (runStep (B := B) hlt ω) := fun ω ↦ by
    have hX := hXh ω; dsimp only [AltCtx.uStep]; conv_lhs => rw [hX, ← hA_avg (P.midStep s (rP ω))]
    dsimp only [uB, AltCtx.midStep]; rw [avgFeedback_apply, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ho := altQodaFeedback_succ_eq_oracle P.X1 P.qHat (stageBatchOracle P.K P.G) hlt ω k
    dsimp only [AltCtx.xhalf, AltCtx.vhat] at hX ho ⊢; rw [ho, hX]; rfl
  have hVT := (P.all_smSq hP T).1 (s + 1) (by omega)
  have hxS := ((P.all_smSq hP s).2.1 (s + 1) le_rfl).2.2.2
  have hAs := smSq_lip hP.2.1 hxS
  have huB : SmSq' ((P.meas μ₀ s).prod (ν s)) (fun hb : P.Hist s × B s ↦ uB hb.1 hb.2) :=
    smSq_smul' (C := 1 / (P.K : ℝ)) measurable_const (fun _ ↦ by rw [abs_of_nonneg (by positivity)])
      (smSq_sum' Finset.univ fun k _ ↦ smSq_sub' (alt_smSq_G_prod hP s hxS k)
        ⟨(hAs.1.comp_measurable measurable_fst : StronglyMeasurable fun hb : P.Hist s × B s ↦
          P.A (P.midStep s hb.1)), hAs.2.comp_fst (ν s)⟩)
  have huB_i : ∀ h, Integrable (uB h) (ν s) := fun h ↦ (iSum (ν s) Finset.univ
    fun k _ ↦ integrable_comp_nodeSample μ₀ k (hg (P.midStep s h)).1).smul (1 / (P.K : ℝ))
  have huB_0 : ∀ h, (∫ b, uB h b ∂ν s) = 0 := fun h ↦ by
    dsimp only [uB]; rw [integral_smul, intSum (ν s) Finset.univ fun k _ ↦
      integrable_comp_nodeSample μ₀ k (hg (P.midStep s h)).1, Finset.sum_eq_zero fun k _ ↦
        (integral_comp_nodeSample μ₀ k (hg (P.midStep s h)).1).trans (hg (P.midStep s h)).2.1,
      smul_zero]
  have hAT_s : SmSq' μT (fun ω : P.Hist T ↦ P.A (P.xhalf ω (s + 1))) := by
    rw [show (fun ω : P.Hist T ↦ P.A (P.xhalf ω (s + 1))) = fun ω ↦ P.A (P.midStep s (rP ω)) from
      funext fun ω ↦ congrArg P.A (hXh ω)]
    exact ⟨hAs.1.comp_measurable (measurable_runPrefix _),
      integrable_comp_runPrefix ν (Nat.le_of_lt hlt) hAs.2⟩
  have hu_p : (fun ω : P.Hist T ↦ ‖P.uStep ω (s + 1)‖ ^ 2) = fun ω ↦
      (fun hb : P.Hist s × B s ↦ ‖uB hb.1 hb.2‖ ^ 2) (P.pref (Nat.succ_le_of_lt hlt) ω) := by
    ext ω; simp [huEq ω, rP, AltCtx.pref, runStep_def, runPrefix_succ_fst (B := B) hlt ω]
  have huT_2 : Integrable (fun ω : P.Hist T ↦ ‖P.uStep ω (s + 1)‖ ^ 2) μT := by
    rw [hu_p]; exact integrable_comp_runPrefix ν (Nat.succ_le_of_lt hlt) huB.2
  have huT_sm : StronglyMeasurable (fun ω : P.Hist T ↦ P.uStep ω (s + 1)) :=
    continuous_sub.comp_stronglyMeasurable (hVT.1.prodMk hAT_s.1)
  have horth : ∀ (W : P.Hist s → E), SmSq' (P.meas μ₀ s) W →
      (∫ ω, ⟪W (rP ω), P.uStep ω (s + 1)⟫ ∂μT) = 0 := fun W hW ↦ by
    simpa only [huEq] using integral_inner_adapted_eq_zero ν hlt W uB
      (int_inner_sq' (hW.1.comp_measurable measurable_fst) huB.1
        (hW.2.comp_fst (ν s)) huB.2) huB_i huB_0
  refine ⟨⟨huT_sm, huT_2⟩, hVT.2, hAT_s.2, horth, fun γs hγm hγb ↦ ⟨?_, ?_⟩⟩
  · have hW : SmSq' (P.meas μ₀ s) (fun h ↦ γs h • P.A (P.midStep s h)) :=
      smSq_smul' hγm hγb hAs
    have hmul_int : ∀ {f : P.Hist T → ℝ}, StronglyMeasurable f → Integrable f μT →
        Integrable (fun ω ↦ f ω * γs (rP ω)) μT := fun {f} hfm hfi ↦
      hfi.norm.mono' (hfm.mul (hγm.comp (measurable_runPrefix _)).stronglyMeasurable
        ).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hγb (rP ω)))
    have hin : Integrable (fun ω ↦ 2 * ⟪γs (rP ω) • P.A (P.midStep s (rP ω)),
        P.uStep ω (s + 1)⟫) μT := (int_inner_sq'
      (hW.1.comp_measurable (measurable_runPrefix _)) huT_sm
      (integrable_comp_runPrefix ν (Nat.le_of_lt hlt) hW.2) huT_2).const_mul 2
    have hexp : (fun ω : P.Hist T ↦ ‖avgFeedback (P.vhat ω) (s + 1)‖ ^ 2 * γs (rP ω)) =
        fun ω ↦ (‖P.A (P.xhalf ω (s + 1))‖ ^ 2 * γs (rP ω) +
          2 * ⟪γs (rP ω) • P.A (P.midStep s (rP ω)), P.uStep ω (s + 1)⟫) +
          ‖P.uStep ω (s + 1)‖ ^ 2 * γs (rP ω) := funext fun ω ↦ by
      conv_lhs => rw [← add_sub_cancel (P.A (P.xhalf ω (s + 1))) (avgFeedback (P.vhat ω) (s + 1)),
        norm_add_sq_real]
      dsimp only [AltCtx.uStep]; rw [hXh ω, inner_smul_left, RCLike.conj_to_real]; ring
    have hiA := hmul_int (hAT_s.1.norm.measurable.pow_const 2).stronglyMeasurable hAT_s.2
    have hiU := hmul_int (huT_sm.norm.measurable.pow_const 2).stronglyMeasurable huT_2
    rw [hexp, integral_add (iAdd hiA hin) hiU, integral_add hiA hin, integral_const_mul,
      horth _ hW, mul_zero, add_zero]
  · intro c₁ c₂ hvar hγnn
    have hprod : (fun ω : P.Hist T ↦ ‖P.uStep ω (s + 1)‖ ^ 2 * γs (rP ω)) = fun ω ↦
        (fun hb : P.Hist s × B s ↦ ‖uB hb.1 hb.2‖ ^ 2 * γs hb.1)
          (P.pref (Nat.succ_le_of_lt hlt) ω) := by
      ext ω; simp [huEq ω, rP, AltCtx.pref, runStep_def, runPrefix_succ_fst (B := B) hlt ω]
    have hAT_p : (fun ω : P.Hist T ↦ ‖P.A (P.xhalf ω (s + 1))‖ ^ 2 * γs (rP ω)) = fun ω ↦
        (fun h ↦ ‖P.A (P.midStep s h)‖ ^ 2 * γs h) (rP ω) := funext fun ω ↦ by rw [hXh ω]
    have hγp_eq : (fun ω : P.Hist T ↦ γs (rP ω)) = fun ω ↦ γs (P.pref (Nat.le_of_lt hlt) ω) := rfl
    have hi_prod : Integrable (fun hb : P.Hist s × B s ↦ ‖uB hb.1 hb.2‖ ^ 2 * γs hb.1)
        ((P.meas μ₀ s).prod (ν s)) :=
      (huB.2).mono' ((huB.1.norm.measurable.pow_const 2).stronglyMeasurable.mul
        (hγm.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable
        (Eventually.of_forall fun hb ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_right (sq_nonneg _) (hγb hb.1))
    have hγ_i : Integrable γs (P.meas μ₀ s) :=
      (integrable_const (1 : ℝ)).mono' hγm.aestronglyMeasurable
        (Eventually.of_forall fun h ↦ by rw [Real.norm_eq_abs]; exact hγb h)
    have hAγ_i : Integrable (fun h ↦ ‖P.A (P.midStep s h)‖ ^ 2 * γs h) (P.meas μ₀ s) :=
      hAs.2.mono' ((hAs.1.norm.measurable.pow_const 2).stronglyMeasurable.mul
        hγm.stronglyMeasurable).aestronglyMeasurable (Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (hγb h))
    rw [hprod, integral_comp_runPrefix ν (Nat.succ_le_of_lt hlt) hi_prod,
      hAT_p, integral_comp_runPrefix ν (Nat.le_of_lt hlt) hAγ_i,
      hγp_eq, integral_comp_runPrefix ν (Nat.le_of_lt hlt) hγ_i]
    change (∫ hb : P.Hist s × B s, ‖uB hb.1 hb.2‖ ^ 2 * γs hb.1 ∂(P.meas μ₀ s).prod (ν s)) ≤ _
    rw [integral_prod _ hi_prod]
    calc (∫ h, (∫ b, ‖uB h b‖ ^ 2 * γs h ∂ν s) ∂P.meas μ₀ s)
        ≤ ∫ h, ((c₁ / (P.K : ℝ)) * (‖P.A (P.midStep s h)‖ ^ 2 * γs h) +
            (c₂ / (P.K : ℝ)) * γs h) ∂P.meas μ₀ s :=
          integral_mono hi_prod.integral_prod_left
            (iAdd (hAγ_i.const_mul _) (hγ_i.const_mul _)) fun h ↦ by
              rw [integral_mul_const]
              have hvar_b := integral_norm_avg_nodeSample_sq_le μ₀
                (fun _ : Fin P.K ↦ fun ω₀ ↦ P.G s (P.midStep s h) ω₀ - P.A (P.midStep s h))
                (fun _ ↦ (hg _).1) (fun _ ↦ (hg _).2.2) (fun _ ↦ (hg _).2.1) (fun _ ↦ hvar h)
              have hm := mul_le_mul_of_nonneg_right hvar_b (hγnn h)
              dsimp only [uB]
              linarith [show (c₁ * ‖P.A (P.midStep s h)‖ ^ 2 + c₂) / (P.K : ℝ) * γs h =
                (c₁ / (P.K : ℝ)) * (‖P.A (P.midStep s h)‖ ^ 2 * γs h) +
                (c₂ / (P.K : ℝ)) * γs h by ring]
      _ = _ := by
          rw [integral_add (hAγ_i.const_mul _) (hγ_i.const_mul _), integral_const_mul,
            integral_const_mul]

omit [SecondCountableTopology E] [CompleteSpace E] [IsProbabilityMeasure μ₀] in
/-- Square-integrability, schedule measurability, `1 / η_{T+1}`, and `(1 + λ_T)^r` integrability
for closed-loop `(Alt)` QODA driven by `stageBatchOracle K G`. -/
theorem altQoda_stage_integrability [IsProbabilityMeasure μ₀] {K T : ℕ}
    (X1 : E) {qHat L : ℝ} (hq : qHat ≤ 1 / 2) {A : E → E} {G : ℕ → E → Ω₀ → E}
    (hL : IsLipschitzOperator L A) (hreg : IsRegularStageOracle μ₀ A G) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let μT := runHistoryMeasure ν T
    let vhat := fun ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T ↦
      altQodaFeedback X1 qHat (stageBatchOracle K G) ω
    let X := fun ω t ↦ altQodaPrimalX X1 qHat (stageBatchOracle K G) ω t
    let xhalf := fun ω t ↦ altQodaMidpointX X1 qHat (stageBatchOracle K G) ω t
    let uStep := fun ω t ↦ avgFeedback (vhat ω) t - A (xhalf ω t)
    (∀ t, StronglyMeasurable (fun ω ↦ xhalf ω t) ∧ Integrable (fun ω ↦ xhalf ω t) μT ∧
      Integrable (fun ω ↦ ‖A (xhalf ω t)‖ ^ 2) μT) ∧
    (∀ t ∈ Icc 1 T, StronglyMeasurable (fun ω ↦ uStep ω t) ∧
      Integrable (fun ω ↦ ‖uStep ω t‖ ^ 2) μT ∧
      Integrable (fun ω ↦ ‖avgFeedback (vhat ω) t‖ ^ 2) μT) ∧
    (∀ t, StronglyMeasurable (fun ω ↦ X ω t) ∧
      Integrable (fun ω ↦ ‖X ω t - X ω (t + 1)‖ ^ 2) μT) ∧
    (∀ t, Integrable (fun ω ↦ cumFeedbackSq (vhat ω) t) μT ∧
      Integrable (fun ω ↦ sqrt (cumFeedbackSq (vhat ω) t)) μT ∧
      Integrable (fun ω ↦ cumDiffSq (X ω) t) μT ∧
      Integrable (fun ω ↦ sqrt (cumDiffSq (X ω) t)) μT ∧
      Integrable (fun ω ↦ ‖X ω (t + 1) - X ω t‖ ^ 2 / altEta (vhat ω) (X ω) t) μT ∧
      Integrable (fun ω ↦ ‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * altEta (vhat ω) (X ω) t)) μT) ∧
    (∀ t, Measurable (fun ω ↦ altEta (vhat ω) (X ω) t) ∧
      Measurable (fun ω ↦ altGamma (vhat ω) qHat t)) ∧
    (Integrable (fun ω ↦ 1 / altEta (vhat ω) (X ω) (T + 1)) μT ∧
      ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
        Integrable (fun ω ↦ (1 + cumFeedbackSq (vhat ω) T) ^ r) μT) := by
  intro ν μT vhat X xhalf uStep
  let P : AltCtx E Ω₀ := ⟨K, X1, qHat, A, G⟩
  have hP : P.Valid μ₀ L := ⟨hq, hL, hreg⟩
  have hall_unb : ∀ N : ℕ,
      (∀ s ≤ N, SmSq' μT (fun ω ↦ avgFeedback (vhat ω) s)) ∧
      (∀ t ≤ N + 1, SmSq' μT (fun ω ↦ X ω t) ∧
        Measurable (fun ω ↦ altEta (vhat ω) (X ω) t) ∧
        Measurable (fun ω ↦ altGamma (vhat ω) qHat t) ∧
        SmSq' μT (fun ω ↦ xhalf ω t)) := fun N ↦ by
    have hs := alt_smSq_from_prev (P := P) hq (n := T) (m := N) fun s _ k ↦ P.vhat_smSq hP T s k
    simp only [AltCtx.vhat, AltCtx.primal, AltCtx.eta, AltCtx.gamma, AltCtx.xhalf, AltCtx.meas,
      altQodaEta_def, altQodaGamma_def] at hs
    exact ⟨hs.1, hs.2.1⟩
  have havg : ∀ s, SmSq' μT (fun ω ↦ avgFeedback (vhat ω) s) :=
    fun s ↦ (hall_unb s).1 s le_rfl
  have hpr : ∀ t, SmSq' μT (fun ω ↦ X ω t) ∧ Measurable (fun ω ↦ altEta (vhat ω) (X ω) t) :=
    fun t ↦ ⟨((hall_unb t).2 t (Nat.le_succ t)).1, ((hall_unb t).2 t (Nat.le_succ t)).2.1⟩
  have hγ : ∀ t, Measurable (fun ω ↦ altGamma (vhat ω) qHat t) :=
    fun t ↦ ((hall_unb t).2 t (Nat.le_succ t)).2.2.1
  have hxh : ∀ t, SmSq' μT (fun ω ↦ xhalf ω t) :=
    fun t ↦ ((hall_unb t).2 t (Nat.le_succ t)).2.2.2
  have hlam_m : ∀ k, Measurable (fun ω ↦ cumFeedbackSq (vhat ω) k) := fun k ↦ by
    simp_rw [cumFeedbackSq_def, ← avgFeedback_eq_nodeAvgVec]
    exact Finset.measurable_sum (Icc 1 k) fun s _ ↦ (havg s).1.norm.measurable.pow_const 2
  have hmu_m : ∀ k, Measurable (fun ω ↦ cumDiffSq (X ω) k) := fun k ↦ by
    simp_rw [cumDiffSq_def]
    exact Finset.measurable_sum (Icc 1 k) fun s _ ↦
      ((hpr s).1.1.sub (hpr (s + 1)).1.1).norm.measurable.pow_const 2
  have hlam : ∀ t, Integrable (fun ω ↦ cumFeedbackSq (vhat ω) t) μT := fun t ↦ by
    simp_rw [cumFeedbackSq_def, ← avgFeedback_eq_nodeAvgVec]
    exact iSum μT _ fun s _ ↦ (havg s).2
  have hmu : ∀ t, Integrable (fun ω ↦ cumDiffSq (X ω) t) μT := fun t ↦ by
    simp_rw [cumDiffSq_def]
    exact iSum μT _ fun s _ ↦ (smSq_sub' (hpr s).1 (hpr (s + 1)).1).2
  have hsqrt_i : ∀ {f : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ},
      Measurable f → (∀ ω, 0 ≤ f ω) → Integrable f μT → Integrable (fun ω ↦ sqrt (f ω)) μT :=
    fun {f} hm hnn hi ↦ (iAdd (integrable_const (1 : ℝ)) hi).mono'
      hm.sqrt.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [Real.sq_sqrt (hnn ω), sq_nonneg (sqrt (f ω) - 1 / 2)])
  have hdiv_i : ∀ t, Integrable (fun ω ↦ ‖X ω (t + 1) - X ω t‖ ^ 2 / altEta (vhat ω) (X ω) t) μT :=
    fun t ↦ by
      have hdiff : ∀ ω, X ω (t + 1) - X ω t =
          (altEta (vhat ω) (X ω) (t + 1) - altEta (vhat ω) (X ω) t) • odaDualY (vhat ω) t -
            altEta (vhat ω) (X ω) (t + 1) • avgFeedback (vhat ω) t := fun ω ↦ by
        rcases eq_or_ne t 0 with rfl | ht0
        · dsimp only [X, vhat]
          simp [altQodaPrimalX, odaDualY_def, avgFeedback_apply]
        · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
          dsimp only [X, altQodaPrimalX]; rw [altPrimalX_eq_odaPrimalX, altPrimalX_eq_odaPrimalX,
            odaPrimalX_def, odaPrimalX_def, odaDualY_succ _ ht1]; module
      have hY : SmSq' μT (fun ω ↦ odaDualY (vhat ω) t) := by
        simp_rw [odaDualY_def]
        have hs := smSq_sum' (Icc 1 (t - 1)) fun s _ ↦ havg s
        exact ⟨continuous_neg.comp_stronglyMeasurable hs.1, by simpa only [norm_neg] using hs.2⟩
      have hratio_bdd : ∀ ω, |altEta (vhat ω) (X ω) (t + 1) - altEta (vhat ω) (X ω) t| /
          altEta (vhat ω) (X ω) t ≤ 1 := fun ω ↦ by
        have hp1 := altEta_pos (vhat ω) (X ω) (t + 1); have hp0 := altEta_pos (vhat ω) (X ω) t
        have han := altEta_antitone (vhat ω) (X ω) (Nat.le_succ t)
        rw [abs_of_nonpos (sub_nonpos.mpr han), div_le_one hp0]; linarith
      have hη1_le : ∀ ω, altEta (vhat ω) (X ω) (t + 1) ≤ altEta (vhat ω) (X ω) t := fun ω ↦
        altEta_antitone (vhat ω) (X ω) (Nat.le_succ t)
      have hsm : StronglyMeasurable fun ω ↦
          ‖X ω (t + 1) - X ω t‖ ^ 2 / altEta (vhat ω) (X ω) t :=
        (((hpr (t + 1)).1.1.sub (hpr t).1.1).norm.measurable.pow_const 2 |>.div (hpr t).2
          ).stronglyMeasurable
      refine (iAdd (hY.2.const_mul 2) ((havg t).2.const_mul 2)).mono' hsm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hη0 := altEta_pos (vhat ω) (X ω) t; have hη1 := altEta_pos (vhat ω) (X ω) (t + 1)
      have hη0_le1 := altEta_le_one (vhat ω) (X ω) t
      have hpt : ‖X ω (t + 1) - X ω t‖ ≤ altEta (vhat ω) (X ω) t *
          (‖odaDualY (vhat ω) t‖ + ‖avgFeedback (vhat ω) t‖) := by
        rw [hdiff ω]; refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη1]
        have hm1 : |altEta (vhat ω) (X ω) (t + 1) - altEta (vhat ω) (X ω) t| ≤
            altEta (vhat ω) (X ω) t :=
          (div_le_one hη0).mp (hratio_bdd ω)
        nlinarith [norm_nonneg (odaDualY (vhat ω) t), norm_nonneg (avgFeedback (vhat ω) t),
          hη1_le ω]
      have hsq : ‖X ω (t + 1) - X ω t‖ ^ 2 ≤ altEta (vhat ω) (X ω) t ^ 2 *
          (2 * ‖odaDualY (vhat ω) t‖ ^ 2 + 2 * ‖avgFeedback (vhat ω) t‖ ^ 2) := by
        have := pow_le_pow_left₀ (norm_nonneg _) hpt 2
        rw [mul_pow] at this
        nlinarith [sq_nonneg (‖odaDualY (vhat ω) t‖ - ‖avgFeedback (vhat ω) t‖),
          sq_nonneg (altEta (vhat ω) (X ω) t)]
      have hdiv : ‖X ω (t + 1) - X ω t‖ ^ 2 / altEta (vhat ω) (X ω) t ≤
          altEta (vhat ω) (X ω) t *
            (2 * ‖odaDualY (vhat ω) t‖ ^ 2 + 2 * ‖avgFeedback (vhat ω) t‖ ^ 2) := by
        rw [div_le_iff₀ hη0]; nlinarith [sq_nonneg (altEta (vhat ω) (X ω) t)]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hη0.le)]
      exact hdiv.trans <| mul_le_of_le_one_left (by positivity) hη0_le1
  refine ⟨fun t ↦ ⟨(hxh t).1, int_of_smSq' (hxh t), (smSq_lip hL (hxh t)).2⟩,
    fun t ht ↦ ?_, fun t ↦ ⟨(hpr t).1.1, (smSq_sub' (hpr t).1 (hpr (t + 1)).1).2⟩,
    fun t ↦ ⟨hlam t, hsqrt_i (hlam_m t) (fun ω ↦ cumFeedbackSq_nonneg _ _) (hlam t), hmu t,
      hsqrt_i (hmu_m t) (fun ω ↦ cumDiffSq_nonneg _ _) (hmu t), hdiv_i t, ?_⟩,
    fun t ↦ ⟨(hpr t).2, hγ t⟩, ?_⟩
  · have hsm_u := (havg t).1.sub (smSq_lip hL (hxh t)).1
    exact ⟨hsm_u, (smSq_sub' (havg t) (smSq_lip hL (hxh t))).2, (havg t).2⟩
  · have heq : (fun ω ↦ ‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * altEta (vhat ω) (X ω) t)) =
        fun ω ↦ (1 / 8 : ℝ) * (‖X ω (t + 1) - X ω t‖ ^ 2 / altEta (vhat ω) (X ω) t) := by
      ext ω; rw [norm_sub_rev (X ω t) (X ω (t + 1))]; ring
    rw [heq]; exact (hdiv_i t).const_mul _
  · have hinv_le : (fun ω ↦ 1 / altEta (vhat ω) (X ω) (T + 1)) =
        fun ω ↦ sqrt (1 + cumFeedbackSq (vhat ω) (T - 1) + cumDiffSq (X ω) (T - 1)) := by
      ext ω; rw [one_div_altEta, show T + 1 - 2 = T - 1 by omega]
    refine ⟨?_, fun {r} hr0 hr1 ↦ ?_⟩
    · rw [hinv_le]
      exact hsqrt_i ((measurable_const.add (hlam_m (T - 1))).add (hmu_m (T - 1)))
        (fun ω ↦ by
          linarith [cumFeedbackSq_nonneg (vhat ω) (T - 1), cumDiffSq_nonneg (X ω) (T - 1)])
        ((iAdd (integrable_const 1) (hlam (T - 1))).add (hmu (T - 1)))
    · have hm : Measurable fun ω ↦ (1 + cumFeedbackSq (vhat ω) T) ^ r :=
        (measurable_const.add (hlam_m T)).pow_const r
      exact (iAdd (integrable_const (1 : ℝ)) (hlam T)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          have h1 : 1 ≤ 1 + cumFeedbackSq (vhat ω) T := by
            linarith [cumFeedbackSq_nonneg (vhat ω) T]
          have hpow := Real.rpow_le_rpow_of_exponent_le h1 hr1
          rw [Real.rpow_one] at hpow
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]; exact hpow)

omit [SecondCountableTopology E] [CompleteSpace E] [IsProbabilityMeasure μ₀] in
/-- Adapted $L^2$-martingale orthogonality for closed-loop `(Alt)` feedback noise $U_t$:
any $(t - 1)$-history-adapted square-integrable `W` has zero expected inner product with
`avgFeedback (vhat ω) t - A (xhalf ω t)`. -/
theorem altQoda_adapted_uStep_integral_zero [CompleteSpace E] [IsProbabilityMeasure μ₀]
    {K T t : ℕ} (hK : 1 ≤ K) (ht1 : 1 ≤ t) (htT : t ≤ T) (X1 : E) {qHat L : ℝ}
    (hq : qHat ≤ 1 / 2) {A : E → E} {G : ℕ → E → Ω₀ → E} (hL : IsLipschitzOperator L A)
    (hreg : IsRegularStageOracle μ₀ A G) (W : RunHistory (fun _ ↦ NodeBatch Ω₀ K) (t - 1) → E)
    (hW_sm : StronglyMeasurable W)
    (hW_sq : Integrable (fun h ↦ ‖W h‖ ^ 2)
      (runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) (t - 1))) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let μT := runHistoryMeasure ν T
    let vhat := fun ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T ↦
      altQodaFeedback X1 qHat (stageBatchOracle K G) ω
    let xhalf := fun ω s ↦ altQodaMidpointX X1 qHat (stageBatchOracle K G) ω s
    Integrable (fun ω ↦ ⟪W (runPrefix (Nat.sub_le t 1 |>.trans htT) ω),
      avgFeedback (vhat ω) t - A (xhalf ω t)⟫) μT ∧
    (∫ ω, ⟪W (runPrefix (Nat.sub_le t 1 |>.trans htT) ω),
      avgFeedback (vhat ω) t - A (xhalf ω t)⟫ ∂μT) = 0 := by
  intro ν μT vhat xhalf
  let P : AltCtx E Ω₀ := ⟨K, X1, qHat, A, G⟩
  have hP : P.Valid μ₀ L := ⟨hq, hL, hreg⟩
  have hlt : t - 1 < T := by omega
  have hts : t - 1 + 1 = t := by omega
  have hst := P.step_props hP hK hlt
  have heq : (fun ω ↦ ⟪W (runPrefix (Nat.sub_le t 1 |>.trans htT) ω),
        avgFeedback (vhat ω) t - A (xhalf ω t)⟫) =
      fun ω ↦ ⟪W (P.pref (Nat.le_of_lt hlt) ω), P.uStep ω (t - 1 + 1)⟫ := funext fun ω ↦ by
    rw [hts]
  rw [heq]
  exact ⟨int_inner_sq' (hW_sm.comp_measurable (measurable_runPrefix _)) hst.1.1
    (integrable_comp_runPrefix ν (Nat.le_of_lt hlt) hW_sq) hst.1.2, hst.2.2.2.1 W ⟨hW_sm, hW_sq⟩⟩

omit [SecondCountableTopology E] [CompleteSpace E] [IsProbabilityMeasure μ₀] in
/-- Zero expectation of `altMartingaleCross`, `p`-independent martingale remainder `martRem`,
adapted variance-split for `γ_t^2`, and noise-difference orthogonality under
`IsRegularStageOracle`. -/
theorem altQoda_martingale_identities [CompleteSpace E] [IsProbabilityMeasure μ₀] {K T : ℕ}
    (hK : 1 ≤ K) (X1 p : E) {qHat L : ℝ} (hq : qHat ≤ 1 / 2) {A : E → E}
    {G : ℕ → E → Ω₀ → E} (hL : IsLipschitzOperator L A) (hreg : IsRegularStageOracle μ₀ A G) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let μT := runHistoryMeasure ν T
    let vhat := fun ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T ↦
      altQodaFeedback X1 qHat (stageBatchOracle K G) ω
    let X := fun ω t ↦ altQodaPrimalX X1 qHat (stageBatchOracle K G) ω t
    let xhalf := fun ω t ↦ altQodaMidpointX X1 qHat (stageBatchOracle K G) ω t
    let η := fun ω t ↦ altEta (vhat ω) (X ω) t
    let γ := fun ω t ↦ altGamma (vhat ω) qHat t
    let V := fun ω t (_ : Fin K) ↦ A (xhalf ω t)
    let U := fun ω t k ↦ vhat ω t k - A (xhalf ω t)
    (Integrable (fun ω ↦ altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) p T) μT ∧
      (∫ ω, altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) p T ∂μT) = 0) ∧
    (∃ martRem : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ,
      Integrable martRem μT ∧ (∫ ω, martRem ω ∂μT) = 0 ∧
      ∀ q ω, (∑ t ∈ Icc 1 T, ⟪nodeAvgVec (U ω t), xhalf ω t - q⟫) -
        altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) q T = martRem ω) ∧
    (∀ t ∈ Icc 1 T,
      (∫ ω, ‖avgFeedback (vhat ω) t‖ ^ 2 ∂μT) =
        (∫ ω, ‖A (xhalf ω t)‖ ^ 2 ∂μT) +
          (∫ ω, ‖avgFeedback (vhat ω) t - A (xhalf ω t)‖ ^ 2 ∂μT)) ∧
    (∀ t ∈ Icc 2 T,
      (∫ ω, γ ω t ^ 2 * ‖avgFeedback (vhat ω) (t - 1) - A (xhalf ω (t - 1))‖ ^ 2 ∂μT) ≤
        (∫ ω, γ ω t ^ 2 * ‖avgFeedback (vhat ω) (t - 1)‖ ^ 2 ∂μT) ∧
      Integrable (fun ω ↦ γ ω t ^ 2 * (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 -
        ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2)) μT ∧
      (∫ ω, γ ω t ^ 2 * (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 -
        ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2) ∂μT) ≤ 0) ∧
    (∀ {c₁ : ℝ} {c₂ : ℕ → ℝ},
      (∀ t ∈ Icc 1 T, ∀ x : E,
        (∫ ω₀, ‖G (t - 1) x ω₀ - A x‖ ^ 2 ∂μ₀) ≤ c₁ * ‖A x‖ ^ 2 + c₂ t) →
      (∀ t ∈ Icc 1 T,
        (∫ ω, ‖avgFeedback (vhat ω) t - A (xhalf ω t)‖ ^ 2 ∂μT) ≤
          (c₁ / (K : ℝ)) * (∫ ω, ‖A (xhalf ω t)‖ ^ 2 ∂μT) + c₂ t / (K : ℝ)) ∧
      (∀ t ∈ Icc 2 T,
        (∫ ω, γ ω t ^ 2 * ‖avgFeedback (vhat ω) (t - 1) - A (xhalf ω (t - 1))‖ ^ 2 ∂μT) ≤
          (c₁ / (K : ℝ)) * (∫ ω, γ ω t ^ 2 * ‖A (xhalf ω (t - 1))‖ ^ 2 ∂μT) +
            (c₂ (t - 1) / (K : ℝ)) * ∫ ω, γ ω t ^ 2 ∂μT) ∧
      (∀ t ∈ Icc 1 T,
        (∫ ω, γ ω t * ‖avgFeedback (vhat ω) t‖ ^ 2 ∂μT) =
          (∫ ω, γ ω t * ‖A (xhalf ω t)‖ ^ 2 ∂μT) +
            (∫ ω, γ ω t * ‖avgFeedback (vhat ω) t - A (xhalf ω t)‖ ^ 2 ∂μT) ∧
        (∫ ω, γ ω t * ‖avgFeedback (vhat ω) t - A (xhalf ω t)‖ ^ 2 ∂μT) ≤
          (c₁ / (K : ℝ)) * (∫ ω, γ ω t * ‖A (xhalf ω t)‖ ^ 2 ∂μT) +
            (c₂ t / (K : ℝ)) * ∫ ω, γ ω t ∂μT)) := by
  intro ν μT vhat X xhalf η γ V U
  let P : AltCtx E Ω₀ := ⟨K, X1, qHat, A, G⟩
  have hP : P.Valid μ₀ L := ⟨hq, hL, hreg⟩
  have hK_pos : 0 < K := by omega
  have hA_avg : ∀ x : E, nodeAvgVec (fun _ : Fin K ↦ A x) = A x := fun x ↦ by
    rw [nodeAvgVec_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      one_div_mul_cancel (Nat.cast_pos.mpr hK_pos).ne', one_smul]
  have hU_avg : ∀ ω t, nodeAvgVec (U ω t) = avgFeedback (vhat ω) t - A (xhalf ω t) := fun ω t ↦ by
    rw [show U ω t = fun k ↦ vhat ω t k - A (xhalf ω t) from rfl, nodeAvgVec_sub,
      ← avgFeedback_eq_nodeAvgVec, hA_avg]
  have hV_avg : ∀ ω t, nodeAvgVec (V ω t) = A (xhalf ω t) := fun ω t ↦ hA_avg _
  have hVhat_eq : ∀ ω t, (fun k ↦ V ω t k + U ω t k) = vhat ω t := fun ω t ↦ by
    ext k; simp [V, U]
  have hsum_zero : ∀ {s : Finset ℕ} (f : ℕ → P.Hist T → ℝ),
      (∀ t ∈ s, Integrable (f t) μT ∧ (∫ ω, f t ω ∂μT) = 0) →
      Integrable (fun ω ↦ ∑ t ∈ s, f t ω) μT ∧ (∫ ω, (∑ t ∈ s, f t ω) ∂μT) = 0 := fun _ hf ↦
    ⟨iSum μT _ fun t ht ↦ (hf t ht).1,
      (intSum μT _ fun t ht ↦ (hf t ht).1).trans (Finset.sum_eq_zero fun t ht ↦ (hf t ht).2)⟩
  let f1 : E → ℕ → P.Hist T → ℝ := fun q t ω ↦ ⟪nodeAvgVec (U ω t), xhalf ω t - q⟫
  let f2 : ℕ → P.Hist T → ℝ := fun t ω ↦ γ ω t * ⟪nodeAvgVec (U ω t), nodeAvgVec (vhat ω (t - 1))⟫
  let f3 : ℕ → P.Hist T → ℝ := fun t ω ↦
    γ ω t * ⟪nodeAvgVec (fun _ : Fin K ↦ A (odaSurrogateHalfX X1 (η ω) (γ ω) (V ω) (U ω) t)),
      nodeAvgVec (U ω (t - 1))⟫
  have hint_m := altQoda_stage_integrability (K := K) (T := T) X1 hq hL hreg
  have hi1 : ∀ q : E, Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, f1 q t ω) μT ∧
      (∫ ω, (∑ t ∈ Icc 1 T, f1 q t ω) ∂μT) = 0 := fun q ↦ hsum_zero (f1 q) fun t ht ↦ by
    have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
    let W : P.Hist (t - 1) → E := fun h ↦ P.xhalf h t - q
    have hW : SmSq' (P.meas μ₀ (t - 1)) W :=
      smSq_sub' ((P.all_smSq hP (t - 1)).2.1 t (by omega)).2.2.2
        ⟨stronglyMeasurable_const, integrable_const _⟩
    have hfeq : f1 q t = fun ω ↦ ⟪W (runPrefix (Nat.sub_le t 1 |>.trans ht2) ω),
        avgFeedback (vhat ω) t - A (xhalf ω t)⟫ := funext fun ω ↦ by
      dsimp only [f1, W, AltCtx.xhalf, P]
      rw [real_inner_comm, hU_avg ω t]
      dsimp only [xhalf]
      rw [altQodaMidpointX_eq_runPrefix (t := t) X1 qHat _
          (Nat.sub_le t 1 |>.trans ht2) (by omega) ω]
    rw [hfeq]; exact altQoda_adapted_uStep_integral_zero hK ht1 ht2 X1 hq hL hreg W hW.1 hW.2
  have hi2 : Integrable (fun ω ↦ ∑ t ∈ Icc 2 T, f2 t ω) μT ∧
      (∫ ω, (∑ t ∈ Icc 2 T, f2 t ω) ∂μT) = 0 := hsum_zero f2 fun t ht ↦ by
    have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
    have hV1 := (P.all_smSq hP (t - 1)).1 (t - 1) le_rfl
    have hγ1 := ((P.all_smSq hP (t - 1)).2.2 t (by omega)).2
    let W : P.Hist (t - 1) → E := fun h ↦ P.gamma h t • avgFeedback (P.vhat h) (t - 1)
    have hW : SmSq' (P.meas μ₀ (t - 1)) W := smSq_smul' hγ1 (fun h ↦ by
      rw [AltCtx.gamma, altQodaGamma_def, abs_of_nonneg (altGamma_pos _ _ _).le]
      exact altGamma_le_one _ hq _) hV1
    have hfeq : f2 t = fun ω ↦ ⟪W (runPrefix (Nat.sub_le t 1 |>.trans ht2) ω),
        avgFeedback (vhat ω) t - A (xhalf ω t)⟫ := funext fun ω ↦ by
      have hv_eq : avgFeedback (vhat ω) (t - 1) =
          avgFeedback (P.vhat (runPrefix (Nat.sub_le t 1 |>.trans ht2) ω)) (t - 1) :=
        avgFeedback_congr' fun k ↦ altQodaFeedback_eq_runPrefix X1 qHat _
          (Nat.sub_le t 1 |>.trans ht2) le_rfl ω k
      dsimp only [f2, W, γ, vhat, AltCtx.gamma, AltCtx.vhat]
      rw [real_inner_comm, ← real_inner_smul_left, hU_avg ω t, ← avgFeedback_eq_nodeAvgVec,
        hv_eq, ← altQodaGamma_def, altQodaGamma_eq_runPrefix (t := t) X1 qHat _
          (Nat.sub_le t 1 |>.trans ht2) (by omega) ω, altQodaGamma_def]
    rw [hfeq]
    exact altQoda_adapted_uStep_integral_zero hK (by omega) ht2 X1 hq hL hreg W hW.1 hW.2
  have hi3 : Integrable (fun ω ↦ ∑ t ∈ Icc 2 T, f3 t ω) μT ∧
      (∫ ω, (∑ t ∈ Icc 2 T, f3 t ω) ∂μT) = 0 := hsum_zero f3 fun t ht ↦ by
    have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht; have hlt : t - 2 < T := by omega
    have hts : t - 2 + 1 = t - 1 := by omega
    let xTilde : P.Hist (t - 2) → E := fun h ↦
      X1 - P.eta h t • (∑ s ∈ Icc 1 (t - 2), avgFeedback (P.vhat h) s) -
        (P.gamma h t + P.eta h t) • A (P.xhalf h (t - 1))
    have hall := P.all_smSq hP (t - 2)
    have hS_sm : SmSq' (P.meas μ₀ (t - 2))
        (fun h ↦ ∑ s ∈ Icc 1 (t - 2), avgFeedback (P.vhat h) s) :=
      smSq_sum' (Icc 1 (t - 2)) fun s hs ↦ hall.1 s (Finset.mem_Icc.mp hs).2
    have hη_sm := (hall.2.2 t (by omega)).1; have hγ_sm := (hall.2.2 t (by omega)).2
    have hA_sm := smSq_lip hL (hall.2.1 (t - 1) (by omega)).2.2.2
    have hxTilde : SmSq' (P.meas μ₀ (t - 2)) xTilde :=
      smSq_sub' (smSq_sub' ⟨stronglyMeasurable_const, integrable_const _⟩
        (smSq_smul' hη_sm (fun h ↦ by
          have hPr_h : altQodaPrimalX P.X1 P.qHat (stageBatchOracle P.K P.G) h =
              altPrimalX P.X1 (P.vhat h) := funext fun r ↦ altQodaPrimalX_def _ _ _ h r
          dsimp only [AltCtx.eta]
          rw [altQodaEta_def, hPr_h, abs_of_nonneg (altEta_pos _ _ _).le]
          exact altEta_le_one _ _ _) hS_sm))
        (smSq_smul' (C := 2) (hγ_sm.add hη_sm) (fun h ↦ by
          have hPr_h : altQodaPrimalX P.X1 P.qHat (stageBatchOracle P.K P.G) h =
              altPrimalX P.X1 (P.vhat h) := funext fun r ↦ altQodaPrimalX_def _ _ _ h r
          dsimp only [Pi.add_apply, AltCtx.gamma, AltCtx.eta]
          rw [altQodaGamma_def, altQodaEta_def, hPr_h]
          have := altGamma_pos (P.vhat h) qHat t; have := altGamma_le_one (P.vhat h) hq t
          have := altEta_pos (P.vhat h) (altPrimalX P.X1 (P.vhat h)) t
          have := altEta_le_one (P.vhat h) (altPrimalX P.X1 (P.vhat h)) t
          rw [abs_of_nonneg (by linarith)]; linarith) hA_sm)
    let W : P.Hist (t - 2) → E := fun h ↦ P.gamma h t • A (xTilde h)
    have hW : SmSq' (P.meas μ₀ (t - 2)) W :=
      smSq_smul' hγ_sm (fun h ↦ by
        dsimp only [AltCtx.gamma]
        rw [altQodaGamma_def, abs_of_nonneg (altGamma_pos _ _ _).le]
        exact altGamma_le_one _ hq _) (smSq_lip hL hxTilde)
    have hst := P.step_props hP hK hlt
    have hfeq : f3 t = fun ω ↦ ⟪W (P.pref (Nat.le_of_lt hlt) ω), P.uStep ω (t - 2 + 1)⟫ :=
      funext fun ω ↦ by
        have hγEq : γ ω t = P.gamma (P.pref (Nat.le_of_lt hlt) ω) t := by
          dsimp only [γ, vhat, AltCtx.gamma]
          rw [← altQodaGamma_def, altQodaGamma_eq_runPrefix (t := t) X1 qHat _
            (Nat.le_of_lt hlt) le_rfl ω]
        have hxEq : odaSurrogateHalfX X1 (η ω) (γ ω) (V ω) (U ω) t =
            xTilde (P.pref (Nat.le_of_lt hlt) ω) := by
          rw [odaSurrogateHalfX_eq X1 (η ω) (γ ω) (V ω) (U ω) ht1]
          have hηEq : η ω t = P.eta (P.pref (Nat.le_of_lt hlt) ω) t := by
            dsimp only [η, X, vhat, AltCtx.eta]
            rw [show (fun s ↦ altQodaPrimalX X1 qHat (stageBatchOracle K G) ω s) =
                altQodaPrimalX X1 qHat (stageBatchOracle K G) ω from rfl,
              ← altQodaEta_def, altQodaEta_eq_runPrefix (t := t) X1 qHat _
                (Nat.le_of_lt hlt) le_rfl ω]
          simp only [xTilde, hV_avg, hVhat_eq, ← avgFeedback_eq_nodeAvgVec, hηEq, hγEq]
          have hS_eq : (∑ s ∈ Icc 1 (t - 2), avgFeedback (vhat ω) s) =
              ∑ s ∈ Icc 1 (t - 2), avgFeedback (P.vhat (P.pref (Nat.le_of_lt hlt) ω)) s :=
            Finset.sum_congr rfl fun s hs ↦ avgFeedback_congr' fun k ↦
              altQodaFeedback_eq_runPrefix X1 qHat _ (Nat.le_of_lt hlt)
                (Finset.mem_Icc.mp hs).2 ω k
          dsimp only [xhalf, AltCtx.xhalf]
          rw [altQodaMidpointX_eq_runPrefix (t := t - 1) X1 qHat _ (Nat.le_of_lt hlt) (by omega) ω,
            hS_eq]
        dsimp only [f3, W, AltCtx.uStep]
        rw [hA_avg, hU_avg ω (t - 1), hγEq, ← real_inner_smul_left, hxEq,
          show t - 2 + 1 = t - 1 from hts]
    rw [hfeq]
    exact ⟨int_inner_sq' (hW.1.comp_measurable (measurable_runPrefix _)) hst.1.1
      (integrable_comp_runPrefix ν (Nat.le_of_lt hlt) hW.2) hst.1.2, hst.2.2.2.1 W hW⟩
  have hcross_eq : ∀ q ω, altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) q T =
      (∑ t ∈ Icc 1 T, f1 q t ω) + ((∑ t ∈ Icc 2 T, f2 t ω) + ∑ t ∈ Icc 2 T, f3 t ω) := by
    intro q ω; rw [altMartingaleCross_def, ← add_assoc]
    have hV1 : (fun r j ↦ V ω r j + U ω r j) = vhat ω := funext fun r ↦ hVhat_eq ω r
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ by rw [hV1]; rfl
    · exact Finset.sum_congr rfl fun t _ ↦ by simp_rw [hVhat_eq]; rfl
  let martRem : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ :=
    fun ω ↦ -((∑ t ∈ Icc 2 T, f2 t ω) + ∑ t ∈ Icc 2 T, f3 t ω)
  have hcross_int : Integrable
      (fun ω ↦ altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) p T) μT := by
    rw [show (fun ω ↦ altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) p T) =
        fun ω ↦ (∑ t ∈ Icc 1 T, f1 p t ω) + ((∑ t ∈ Icc 2 T, f2 t ω) + ∑ t ∈ Icc 2 T, f3 t ω)
      from funext (hcross_eq p)]
    exact (hi1 p).1.add (hi2.1.add hi3.1)
  have hcross : (∫ ω, altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) p T ∂μT) = 0 := by
    rw [show (fun ω ↦ altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) p T) =
        fun ω ↦ (∑ t ∈ Icc 1 T, f1 p t ω) + ((∑ t ∈ Icc 2 T, f2 t ω) + ∑ t ∈ Icc 2 T, f3 t ω)
      from funext (hcross_eq p),
      integral_add (hi1 p).1 (iAdd hi2.1 hi3.1), integral_add hi2.1 hi3.1,
      (hi1 p).2, hi2.2, hi3.2]
    ring
  have hmart : Integrable martRem μT ∧ (∫ ω, martRem ω ∂μT) = 0 ∧ ∀ q ω,
      (∑ t ∈ Icc 1 T, ⟪nodeAvgVec (U ω t), xhalf ω t - q⟫) -
        altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) q T = martRem ω :=
    ⟨(hi2.1.add hi3.1).neg, by rw [integral_neg, integral_add hi2.1 hi3.1, hi2.2, hi3.2]; ring,
      fun q ω ↦ by rw [hcross_eq q ω]; dsimp only [f1, martRem]; ring⟩
  have hγ_step : ∀ {r : ℕ} (ht : r < T) (g : P.Hist r → ℝ), Measurable g → (∀ h, |g h| ≤ 1) →
      (∀ h, 0 ≤ g h) →
      (∫ ω, ‖avgFeedback (vhat ω) (r + 1)‖ ^ 2 * g (P.pref (Nat.le_of_lt ht) ω) ∂μT) =
        (∫ ω, ‖A (xhalf ω (r + 1))‖ ^ 2 * g (P.pref (Nat.le_of_lt ht) ω) ∂μT) +
          (∫ ω, ‖avgFeedback (vhat ω) (r + 1) - A (xhalf ω (r + 1))‖ ^ 2 *
            g (P.pref (Nat.le_of_lt ht) ω) ∂μT) := fun ht g hm hb _ ↦
    (P.step_props hP hK ht).2.2.2.2 g hm hb |>.1
  have h1_eq : ∀ t ∈ Icc 1 T, (∫ ω, ‖avgFeedback (vhat ω) t‖ ^ 2 ∂μT) =
      (∫ ω, ‖A (xhalf ω t)‖ ^ 2 ∂μT) + (∫ ω, ‖avgFeedback (vhat ω) t - A (xhalf ω t)‖ ^ 2 ∂μT) :=
    fun t ht ↦ by
      have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht; have hts : t - 1 + 1 = t := by omega
      have hp := hγ_step (by omega : t - 1 < T) (fun _ ↦ (1 : ℝ)) measurable_const
        (fun _ ↦ by norm_num) (fun _ ↦ zero_le_one)
      simpa only [hts, mul_one] using hp
  have hγ2_step : ∀ t (ht : t ∈ Icc 2 T),
      let g : P.Hist (t - 2) → ℝ := fun h ↦ P.gamma h t ^ 2
      Measurable g ∧ (∀ h, |g h| ≤ 1) ∧ (∀ h, 0 ≤ g h) ∧
        ∀ ω, γ ω t ^ 2 =
          g (P.pref (Nat.le_of_lt (by have := Finset.mem_Icc.mp ht; omega : t - 2 < T)) ω) :=
    fun t ht ↦ by
      have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      have hm := ((P.all_smSq hP (t - 2)).2.2 t (by omega)).2
      refine ⟨hm.pow_const 2, fun h ↦ ?_, fun _ ↦ sq_nonneg _, fun ω ↦ by
        dsimp only [γ, vhat, AltCtx.gamma]
        rw [← altQodaGamma_def, altQodaGamma_eq_runPrefix (t := t) X1 qHat _
          (Nat.le_of_lt (by omega : t - 2 < T)) le_rfl ω]⟩
      dsimp only [AltCtx.gamma]; rw [altQodaGamma_def, abs_of_nonneg (sq_nonneg _)]
      nlinarith [altGamma_pos (P.vhat h) qHat t, altGamma_le_one (P.vhat h) hq t]
  have hγ2_le : ∀ t ∈ Icc 2 T,
      (∫ ω, γ ω t ^ 2 * ‖avgFeedback (vhat ω) (t - 1) - A (xhalf ω (t - 1))‖ ^ 2 ∂μT) ≤
        (∫ ω, γ ω t ^ 2 * ‖avgFeedback (vhat ω) (t - 1)‖ ^ 2 ∂μT) ∧
      Integrable (fun ω ↦ γ ω t ^ 2 * (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 -
        ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2)) μT ∧
      (∫ ω, γ ω t ^ 2 * (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 -
        ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2) ∂μT) ≤ 0 := fun t ht ↦ by
    have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht; have hts : t - 2 + 1 = t - 1 := by omega
    rcases hγ2_step t ht with ⟨hm, hb, hnn, hge⟩
    have hpy := (P.step_props hP hK (by omega : t - 2 < T)).2.2.2.2 _ hm hb |>.1
    have hmul_γ2 : ∀ {f : P.Hist T → ℝ}, StronglyMeasurable f → Integrable f μT →
        (∀ ω, 0 ≤ f ω) → Integrable (fun ω ↦ γ ω t ^ 2 * f ω) μT := fun {f} hfm hfi hnnf ↦
      hfi.mono' (((hint_m.2.2.2.2.1 t).2.pow_const 2).stronglyMeasurable.mul
        hfm).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hnnf ω)]
        have := altGamma_pos (vhat ω) qHat t; have := altGamma_le_one (vhat ω) hq t
        exact mul_le_of_le_one_left (hnnf ω) (by nlinarith))
    have ht1_mem : t - 1 ∈ Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hiV := hmul_γ2 (((P.all_smSq hP T).1 (t - 1) (by omega)).1.norm.measurable.pow_const
      2).stronglyMeasurable (hint_m.2.1 (t - 1) ht1_mem).2.2 (fun _ ↦ sq_nonneg _)
    have hiU := hmul_γ2 ((hint_m.2.1 (t - 1) ht1_mem).1.norm.measurable.pow_const
      2).stronglyMeasurable (hint_m.2.1 (t - 1) ht1_mem).2.1 (fun _ ↦ sq_nonneg _)
    have heq_py : (∫ ω, γ ω t ^ 2 * ‖avgFeedback (vhat ω) (t - 1)‖ ^ 2 ∂μT) =
        (∫ ω, γ ω t ^ 2 * ‖A (xhalf ω (t - 1))‖ ^ 2 ∂μT) +
          (∫ ω, γ ω t ^ 2 * ‖avgFeedback (vhat ω) (t - 1) - A (xhalf ω (t - 1))‖ ^ 2 ∂μT) := by
      simp_rw [mul_comm (γ _ t ^ 2), hge]
      dsimp only [P, AltCtx.uStep, AltCtx.vhat, AltCtx.xhalf, AltCtx.A, AltCtx.K, AltCtx.X1,
        AltCtx.qHat, AltCtx.G, AltCtx.meas] at hpy ⊢
      simpa only [hts] using hpy
    have hAnn : 0 ≤ ∫ ω, γ ω t ^ 2 * ‖A (xhalf ω (t - 1))‖ ^ 2 ∂μT :=
      integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsub_eq : (fun ω ↦ γ ω t ^ 2 * (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 -
          ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2)) =
        fun ω ↦ γ ω t ^ 2 * ‖avgFeedback (vhat ω) (t - 1) - A (xhalf ω (t - 1))‖ ^ 2 -
          γ ω t ^ 2 * ‖avgFeedback (vhat ω) (t - 1)‖ ^ 2 := funext fun ω ↦ by
      rw [hU_avg, ← avgFeedback_eq_nodeAvgVec]; ring
    refine ⟨by linarith, hsub_eq ▸ hiU.sub hiV, ?_⟩
    rw [hsub_eq, integral_sub hiU hiV]; linarith
  refine ⟨⟨hcross_int, hcross⟩, ⟨martRem, hmart⟩, h1_eq, hγ2_le,
      fun {c₁ c₂} hvar ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht; have hts : t - 1 + 1 = t := by omega
    have hvb := (P.step_props hP hK (by omega : t - 1 < T)).2.2.2.2 (fun _ ↦ 1) measurable_const
      (fun _ ↦ by norm_num) |>.2 (fun h ↦ hvar t ht _) (fun _ ↦ zero_le_one)
    simp only [hts, mul_one, integral_const, probReal_univ, one_smul] at hvb; exact hvb
  · have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht; have hts : t - 2 + 1 = t - 1 := by omega
    rcases hγ2_step t ht with ⟨hm, hb, hnn, hge⟩
    have hvb := (P.step_props hP hK (by omega : t - 2 < T)).2.2.2.2 _ hm hb |>.2
      (fun h ↦ hvar (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) _) hnn
    simp_rw [mul_comm (γ _ t ^ 2), hge]
    dsimp only [P, AltCtx.uStep, AltCtx.vhat, AltCtx.xhalf, AltCtx.A, AltCtx.K, AltCtx.X1,
      AltCtx.qHat, AltCtx.G, AltCtx.meas] at hvb ⊢
    simpa only [hts] using hvb
  · have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht; have hts : t - 1 + 1 = t := by omega
    let g : P.Hist (t - 1) → ℝ := fun h ↦ P.gamma h t
    have hm := ((P.all_smSq hP (t - 1)).2.2 t (by omega)).2
    have hb : ∀ h, |g h| ≤ 1 := fun h ↦ by
      dsimp only [g, AltCtx.gamma]
      rw [altQodaGamma_def, abs_of_nonneg (altGamma_pos _ _ _).le]; exact altGamma_le_one _ hq _
    have hge : ∀ ω, γ ω t = g (P.pref (Nat.le_of_lt (by omega : t - 1 < T)) ω) := fun ω ↦ by
      dsimp only [g, γ, vhat, AltCtx.gamma]
      rw [← altQodaGamma_def, altQodaGamma_eq_runPrefix (t := t) X1 qHat _
        (Nat.le_of_lt (by omega : t - 1 < T)) (by omega) ω]
    have hsp := (P.step_props hP hK (by omega : t - 1 < T)).2.2.2.2 g hm hb
    have hpy := hsp.1
    have hvb := hsp.2 (fun h ↦ hvar t ht _) fun h ↦ by
      dsimp only [g, AltCtx.gamma]; rw [altQodaGamma_def]; exact (altGamma_pos _ _ _).le
    simp_rw [mul_comm (γ _ t), hge]
    dsimp only [P, AltCtx.uStep, AltCtx.vhat, AltCtx.xhalf, AltCtx.A, AltCtx.K, AltCtx.X1,
      AltCtx.qHat, AltCtx.G, AltCtx.meas] at hpy hvb ⊢
    exact ⟨by simpa only [hts] using hpy, by simpa only [hts] using hvb⟩

omit [SecondCountableTopology E] [CompleteSpace E] [IsProbabilityMeasure μ₀] in
/-- Expected restricted-gap bound for `altQodaErgodicMidpoint` from a pathwise template bound
that holds almost surely on `RunHistory`. -/
theorem altQoda_expected_restrictedGap_le [SecondCountableTopology E] [CompleteSpace E]
    [IsProbabilityMeasure μ₀] {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (X1 : E) {qHat L D : ℝ}
    (hq : qHat ≤ 1 / 2) {A : E → E} {G : ℕ → E → Ω₀ → E} {Xcal : Set E}
    (hX_ne : Xcal.Nonempty) (hmono : IsMonotoneOperator A) (hL : IsLipschitzOperator L A)
    (hreg : IsRegularStageOracle μ₀ A G) (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D)
    {R : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ}
    (hR_int : Integrable R (runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T))
    (hR : ∀ᵐ ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T
        ∂runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T,
      ∀ p ∈ Xcal,
        let vhat := altQodaFeedback X1 qHat (stageBatchOracle K G) ω
        let xhalf := altQodaMidpointX X1 qHat (stageBatchOracle K G) ω
        (∑ t ∈ Icc 1 T, ⟪avgFeedback vhat t, xhalf t - p⟫) ≤ R ω) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let μT := runHistoryMeasure ν T
    let vhat := fun ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T ↦
      altQodaFeedback X1 qHat (stageBatchOracle K G) ω
    let xhalf := fun ω t ↦ altQodaMidpointX X1 qHat (stageBatchOracle K G) ω t
    let uStep := fun ω t ↦ avgFeedback (vhat ω) t - A (xhalf ω t)
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω)) μT ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω) ∂μT) ≤
      (1 / (T : ℝ)) * ((∫ ω, R ω ∂μT) +
        ∫ ω, sSup ((fun p ↦ ∑ t ∈ Icc 1 T, ⟪uStep ω t, p - xhalf ω t⟫) '' Xcal) ∂μT) ∧
    (Integrable (fun ω ↦ sSup ((fun p ↦ ∑ t ∈ Icc 1 T, ⟪uStep ω t, p - xhalf ω t⟫) '' Xcal)) μT ∧
      (∫ ω, sSup ((fun p ↦ ∑ t ∈ Icc 1 T, ⟪uStep ω t, p - xhalf ω t⟫) '' Xcal) ∂μT) =
        (∫ ω, sSup ((fun p ↦ ⟪∑ t ∈ Icc 1 T, uStep ω t, p - X1⟫) '' Xcal) ∂μT) ∧
      (∫ ω, sSup ((fun p ↦ ⟪∑ t ∈ Icc 1 T, uStep ω t, p - X1⟫) '' Xcal) ∂μT) ≤
        D * sqrt (∑ t ∈ Icc 1 T, ∫ ω, ‖uStep ω t‖ ^ 2 ∂μT)) := by
  intro ν μT vhat xhalf uStep
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint := altQoda_stage_integrability (K := K) (T := T) X1 hq hL hreg
  let erg : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → E :=
    altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T
  have herg_eq : erg = fun ω ↦ (1 / (T : ℝ)) • ∑ t ∈ Icc 1 T, xhalf ω t :=
    funext fun ω ↦ by simp [erg, altQodaErgodicMidpoint_def, ergodicMidpoint_def]; rfl
  have herg_sm : StronglyMeasurable erg := by
    rw [herg_eq]; refine StronglyMeasurable.const_smul ?_ _
    rw [← Finset.sum_fn]; exact Finset.stronglyMeasurable_sum _ fun t _ ↦ (hint.1 t).1
  have herg_int : Integrable erg μT := by
    rw [herg_eq]; exact (iSum μT _ fun t _ ↦ (hint.1 t).2.1).smul _
  have hgap := integrable_restrictedGap_of_integrable hX_ne hL hD_nn hD herg_sm herg_int
  let Zs : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → E := fun ω ↦ ∑ t ∈ Icc 1 T, uStep ω t
  have hZ_sm : StronglyMeasurable Zs := by
    dsimp only [Zs]; rw [← Finset.sum_fn]
    exact Finset.stronglyMeasurable_sum _ fun t ht ↦ (hint.2.1 t ht).1
  have hZ_int : Integrable Zs μT := iSum μT _ fun t ht ↦
    int_of_smSq' ⟨(hint.2.1 t ht).1, (hint.2.1 t ht).2.1⟩
  let sup0 := fun ω ↦ sSup ((fun p ↦ ⟪Zs ω, p - X1⟫) '' Xcal)
  have hsup0 := integrable_sSup_inner_sub_of_integrable hX_ne X1 hD hZ_sm hZ_int
  let P : AltCtx E Ω₀ := ⟨K, X1, qHat, A, G⟩
  have hP : P.Valid μ₀ L := ⟨hq, hL, hreg⟩
  let sh : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ :=
    fun ω ↦ ∑ t ∈ Icc 1 T, ⟪X1 - xhalf ω t, uStep ω t⟫
  have hsh0 : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, ⟪xhalf ω t - X1, uStep ω t⟫) μT ∧
      (∫ ω, (∑ t ∈ Icc 1 T, ⟪xhalf ω t - X1, uStep ω t⟫) ∂μT) = 0 := by
    have hstep : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦ ⟪xhalf ω t - X1, uStep ω t⟫) μT ∧
        (∫ ω, ⟪xhalf ω t - X1, uStep ω t⟫ ∂μT) = 0 := fun t ht ↦ by
      have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      let W : P.Hist (t - 1) → E := fun h ↦ P.xhalf h t - X1
      have hW : SmSq' (P.meas μ₀ (t - 1)) W :=
        smSq_sub' ((P.all_smSq hP (t - 1)).2.1 t (by omega)).2.2.2
          ⟨stronglyMeasurable_const, integrable_const _⟩
      have heq : (fun ω ↦ ⟪xhalf ω t - X1, uStep ω t⟫) = fun ω ↦
          ⟪W (runPrefix (Nat.sub_le t 1 |>.trans ht2) ω), avgFeedback (vhat ω) t - A (xhalf ω t)⟫ :=
        funext fun ω ↦ by
          dsimp only [W, uStep, xhalf, AltCtx.xhalf]
          rw [altQodaMidpointX_eq_runPrefix (t := t) X1 qHat _
            (Nat.sub_le t 1 |>.trans ht2) (by omega) ω]
      rw [heq]
      exact altQoda_adapted_uStep_integral_zero hK ht1 ht2 X1 hq hL hreg W hW.1 hW.2
    exact ⟨iSum μT _ fun t ht ↦ (hstep t ht).1,
      (intSum μT _ fun t ht ↦ (hstep t ht).1).trans (Finset.sum_eq_zero fun t ht ↦ (hstep t ht).2)⟩
  have hsh_neg : sh = fun ω ↦ -(∑ t ∈ Icc 1 T, ⟪xhalf ω t - X1, uStep ω t⟫) := by
    ext ω; dsimp only [sh]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [show X1 - xhalf ω t = -(xhalf ω t - X1) by abel, inner_neg_left]
  have hsh_i : Integrable sh μT := by rw [hsh_neg]; exact hsh0.1.neg
  have hbdd0 : ∀ ω, BddAbove ((fun p ↦ ⟪Zs ω, p - X1⟫) '' Xcal) := fun ω ↦ ⟨D * ‖Zs ω‖, by
    rintro _ ⟨p, hp, rfl⟩; have h1 := real_inner_le_norm (Zs ω) (p - X1)
    rw [norm_sub_rev] at h1; nlinarith [hD p hp, norm_nonneg (Zs ω)]⟩
  have hfun : ∀ ω, (fun p ↦ ∑ t ∈ Icc 1 T, ⟪uStep ω t, p - xhalf ω t⟫) =
      fun p ↦ ⟪Zs ω, p - X1⟫ + sh ω := fun ω ↦ by
    ext p; dsimp only [Zs, sh]; rw [sum_inner, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [real_inner_comm (uStep ω t) (X1 - xhalf ω t), ← inner_add_right, sub_add_sub_cancel]
  let supF := fun ω ↦ sSup ((fun p ↦ ∑ t ∈ Icc 1 T, ⟪uStep ω t, p - xhalf ω t⟫) '' Xcal)
  have hsupF_eq : supF = fun ω ↦ sup0 ω + sh ω := funext fun ω ↦ by
    dsimp only [supF, sup0]; rw [hfun ω, sSup_image_add_const hX_ne (hbdd0 ω) (sh ω)]
  have hsupF_i : Integrable supF μT := by rw [hsupF_eq]; exact iAdd hsup0 hsh_i
  have hsupF_int : (∫ ω, supF ω ∂μT) = ∫ ω, sup0 ω ∂μT := by
    rw [hsupF_eq, integral_add hsup0 hsh_i, hsh_neg, integral_neg, hsh0.2, neg_zero, add_zero]
  have horth : ∀ {a b}, a ∈ Icc 1 T → b ∈ Icc 1 T → a < b →
      (∫ ω, ⟪uStep ω a, uStep ω b⟫ ∂μT) = 0 := fun {a b} ha hb hab ↦ by
    have ⟨_, _⟩ := Finset.mem_Icc.mp ha; have ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
    let W : P.Hist (b - 1) → E := fun h ↦ P.uStep h a
    have hW : SmSq' (P.meas μ₀ (b - 1)) W := smSq_sub'
      ((P.all_smSq hP (b - 1)).1 a (by omega))
      (smSq_lip hL ((P.all_smSq hP (b - 1)).2.1 a (by omega)).2.2.2)
    rw [show (fun ω ↦ ⟪uStep ω a, uStep ω b⟫) = fun ω ↦
        ⟪W (runPrefix (Nat.sub_le b 1 |>.trans hb2) ω), avgFeedback (vhat ω) b - A (xhalf ω b)⟫ from
      funext fun ω ↦ by
        dsimp only [W, uStep, xhalf, AltCtx.uStep, AltCtx.vhat, AltCtx.xhalf]
        rw [avgFeedback_congr' fun k ↦ altQodaFeedback_eq_runPrefix X1 qHat _
            (Nat.sub_le b 1 |>.trans hb2) (by omega) ω k,
          altQodaMidpointX_eq_runPrefix (t := a) X1 qHat _
            (Nat.sub_le b 1 |>.trans hb2) (by omega) ω]]
    exact (altQoda_adapted_uStep_integral_zero hK hb1 hb2 X1 hq hL hreg W hW.1 hW.2).2
  have hlem := lem_sum_of_noise_sup μT hX_ne X1 hD_nn
    (fun p hp ↦ by rw [norm_sub_rev]; exact hD p hp) (fun t ω ↦ uStep ω t) T hsup0 hZ_int.norm
    (fun s hs t ht ↦ int_inner_sq' (hint.2.1 s hs).1 (hint.2.1 t ht).1
      (hint.2.1 s hs).2.1 (hint.2.1 t ht).2.1)
    fun s hs t ht hne ↦ by
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact horth hs ht hab
      · rw [show (fun ω ↦ ⟪uStep ω s, uStep ω t⟫) = fun ω ↦ ⟪uStep ω t, uStep ω s⟫ from
          funext fun _ ↦ real_inner_comm _ _]
        exact horth ht hs hba
  have hmono_ae : (∫ ω, restrictedGap A Xcal (erg ω) ∂μT) ≤
      (1 / (T : ℝ)) * ((∫ ω, R ω ∂μT) + ∫ ω, supF ω ∂μT) := by
    have hpt : ∀ᵐ ω ∂μT, restrictedGap A Xcal (erg ω) ≤ (1 / (T : ℝ)) * (R ω + supF ω) := by
      filter_upwards [hR] with ω hω
      refine restrictedGap_le_of_forall_le hX_ne fun p hp ↦ ?_
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hT_pos]
      have hm := monotone_inner_ergodicMidpoint_le hmono (xhalf ω) hT p
      have hid : (∑ t ∈ Icc 1 T, ⟪A (xhalf ω t), xhalf ω t - p⟫) =
          (∑ t ∈ Icc 1 T, ⟪avgFeedback (vhat ω) t, xhalf ω t - p⟫) +
            ∑ t ∈ Icc 1 T, ⟪uStep ω t, p - xhalf ω t⟫ := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show A (xhalf ω t) = avgFeedback (vhat ω) t - uStep ω t by dsimp only [uStep]; abel,
          inner_sub_left, show p - xhalf ω t = -(xhalf ω t - p) by abel, inner_neg_right]; ring
      have hsup_pt : (∑ t ∈ Icc 1 T, ⟪uStep ω t, p - xhalf ω t⟫) ≤ supF ω := by
        rw [congrFun hsupF_eq ω, congrFun (hfun ω) p]
        exact add_le_add (le_csSup (hbdd0 ω) ⟨p, hp, rfl⟩) le_rfl
      change (T : ℝ) * ⟪A p, erg ω - p⟫ ≤ _
      dsimp only [erg]; rw [altQodaErgodicMidpoint_def] at *; linarith [hω p hp]
    refine le_trans (integral_mono_ae hgap ((iAdd hR_int hsupF_i).const_mul (1 / (T : ℝ))) hpt) ?_
    rw [integral_const_mul, integral_add hR_int hsupF_i]
  exact ⟨hgap, hmono_ae, hsupF_i, hsupF_int, hlem⟩

omit [SecondCountableTopology E] [CompleteSpace E] [IsProbabilityMeasure μ₀] in
/-- Almost-sure boundedness propagation along closed-loop `(Alt)` QODA trajectories on
`RunHistory`: if `‖G s x ω₀‖ ≤ J_eff` a.s. at each fixed `x`, then `‖altQodaFeedback ... ω t k‖ ≤
J_eff` for all $1 \le t \le T$ and $k \in \mathrm{Fin}\ K$ almost surely. -/
theorem ae_altQodaFeedback_norm_le [IsProbabilityMeasure μ₀] {K T : ℕ}
    (X1 : E) {qHat L J_eff : ℝ} (hq : qHat ≤ 1 / 2) {A : E → E} {G : ℕ → E → Ω₀ → E}
    (hL : IsLipschitzOperator L A) (hreg : IsRegularStageOracle μ₀ A G)
    (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff) :
    ∀ᵐ ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T
      ∂runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T,
      ∀ t ∈ Icc 1 T, ∀ k : Fin K,
        ‖altQodaFeedback X1 qHat (stageBatchOracle K G) ω t k‖ ≤ J_eff := by
  let ν : ℕ → Measure (NodeBatch Ω₀ K) := fun _ ↦ nodeBatchMeasure μ₀ K
  let P : AltCtx E Ω₀ := ⟨K, X1, qHat, A, G⟩
  have hP : P.Valid μ₀ L := ⟨hq, hL, hreg⟩
  suffices h : ∀ n : ℕ, ∀ᵐ ω : P.Hist n ∂runHistoryMeasure ν n,
      ∀ t ∈ Icc 1 n, ∀ k : Fin K, ‖P.vhat ω t k‖ ≤ J_eff from h T
  intro n; induction n with
  | zero => exact ae_of_all _ fun _ t ht ↦ by simp at ht
  | succ m ih =>
      have hm_set : MeasurableSet {hb : P.Hist m × NodeBatch Ω₀ K |
          ∀ k : Fin K, ‖G m (P.midStep m hb.1) (nodeSample hb.2 k)‖ ≤ J_eff} := by
        rw [show {hb : P.Hist m × NodeBatch Ω₀ K |
            ∀ k : Fin K, ‖G m (P.midStep m hb.1) (nodeSample hb.2 k)‖ ≤ J_eff} =
            ⋂ k : Fin K, {hb : P.Hist m × NodeBatch Ω₀ K |
              ‖G m (P.midStep m hb.1) (nodeSample hb.2 k)‖ ≤ J_eff} from by ext; simp]
        refine MeasurableSet.iInter fun k ↦ measurableSet_le ?_ measurable_const
        have hx := ((P.all_smSq hP m).2.1 (m + 1) le_rfl).2.2.2.1
        exact (hreg.1 m (hx.comp_measurable measurable_fst)
          ((measurable_nodeSample k).comp measurable_snd)).norm.measurable
      have hae_step : ∀ᵐ hb : P.Hist m × NodeBatch Ω₀ K
          ∂(runHistoryMeasure ν m).prod (ν m),
          ∀ k : Fin K, ‖G m (P.midStep m hb.1) (nodeSample hb.2 k)‖ ≤ J_eff :=
        (Measure.ae_prod_mem_iff_ae_ae_mem hm_set).mpr <|
          ae_of_all _ fun h ↦ ae_nodeBatchMeasure_forall (hJ m (P.midStep m h))
      have hae_prev : ∀ᵐ hb : P.Hist m × NodeBatch Ω₀ K
          ∂(runHistoryMeasure ν m).prod (ν m),
          ∀ t ∈ Icc 1 m, ∀ k : Fin K, ‖P.vhat hb.1 t k‖ ≤ J_eff :=
        (Measure.quasiMeasurePreserving_fst (μ := runHistoryMeasure ν m) (ν := ν m)).ae ih
      change ∀ᵐ hb : P.Hist m × NodeBatch Ω₀ K ∂(runHistoryMeasure ν m).prod (ν m),
        ∀ t ∈ Icc 1 (m + 1), ∀ k : Fin K, ‖P.vhat (n := m + 1) hb t k‖ ≤ J_eff
      filter_upwards [hae_prev, hae_step] with hb hprev hstep t ht k
      have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      by_cases htm : t ≤ m
      · have hsucc : P.vhat (n := m + 1) hb t k = P.vhat hb.1 t k := by
          dsimp only [AltCtx.vhat]; rw [altQodaFeedback_succ (n := m) _ _ _ hb]; simp [htm]
        rw [hsucc]; exact hprev t (Finset.mem_Icc.mpr ⟨ht1, htm⟩) k
      · obtain rfl : t = m + 1 := by omega
        have hPr : altPrimalX X1 (altQodaFeedback X1 qHat (stageBatchOracle K G) hb.1) =
            altQodaPrimalX X1 qHat (stageBatchOracle K G) hb.1 :=
          funext fun s ↦ (altQodaPrimalX_def _ _ _ hb.1 s).symm
        have hGam : altGamma (altQodaFeedback X1 qHat (stageBatchOracle K G) hb.1) qHat =
            altQodaGamma X1 qHat (stageBatchOracle K G) hb.1 :=
          funext fun r ↦ (altQodaGamma_def _ _ _ hb.1 r).symm
        have hEta : altEta (altQodaFeedback X1 qHat (stageBatchOracle K G) hb.1)
              (altPrimalX X1 (altQodaFeedback X1 qHat (stageBatchOracle K G) hb.1)) =
            altQodaEta X1 qHat (stageBatchOracle K G) hb.1 :=
          funext fun r ↦ by rw [hPr, altQodaEta_def]
        have hsucc : P.vhat (n := m + 1) hb (m + 1) k =
            G m (P.midStep m hb.1) (nodeSample hb.2 k) := by
          dsimp only [AltCtx.vhat]
          rw [altQodaFeedback_succ (n := m) _ _ _ hb]
          simp only [Nat.not_succ_le_self, ↓reduceIte]
          dsimp only [AltCtx.midStep, AltCtx.xhalf]
          rw [hGam, hEta, ← altQodaMidpointX_def]; rfl
        rw [hsucc]; exact hstep k

/-- Almost-sure lifting from `μ` to `μ.prod (coinMeasure d)` for quantized dual vectors under
`IsAlmostSureBounded`. -/
lemma ae_norm_quantSample_stochasticDualVector_le {d M : ℕ} (S : ℕ → LayerQuantScheme d M)
    {q : ℝ} (hq : 1 ≤ q) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)} {J : ℝ}
    (hJ : IsAlmostSureBounded μ (stochasticDualVector A U) J) (s : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ωθ : Ω × CoinSpace d ∂μ.prod (coinMeasure d),
      ‖quantSample (S s) q (stochasticDualVector A U x ωθ.1) ωθ.2‖ ≤ (d : ℝ) * J := by
  have hae := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := coinMeasure d)).ae (hJ.2 x)
  filter_upwards [hae] with ωθ hω
  exact (norm_quantSample_le (S s) hq (stochasticDualVector A U x ωθ.1) ωθ.2).trans
    (mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg d))

end AltExecutionCore

end BoundedStageExecution

end Papers.arxiv_2505_14371
