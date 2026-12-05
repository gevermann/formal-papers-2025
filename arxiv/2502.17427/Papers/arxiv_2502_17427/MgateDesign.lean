module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17427.GeneralMultigroup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MGATE Algorithm (Algorithm 2) and Regret Decomposition

This module formalizes the MGATE algorithm (`\label{alg:AMGATE}`, Algorithm 2) of *Stronger
Neyman Regret Guarantees for Adaptive Experimental Design* (`arXiv:2502.17427v1`,
`arxiv_version.tex`), together with its causal measurability,
clipping, adaptive design packaging, scale-free sleeping-experts regret bound, and regret
decomposition into sleeping-experts regret plus worst-case per-group conditional Neyman regret.

## Main declarations

- `Papers.arxiv_2502_17427.groupActiveCount`: cumulative active count $n_{t+1, i}$.
- `Papers.arxiv_2502_17427.mgateGroupProb`, `Papers.arxiv_2502_17427.mgateFtrlWeights`,
  `Papers.arxiv_2502_17427.mgateWeights`, `Papers.arxiv_2502_17427.mgateDesign`,
  `Papers.arxiv_2502_17427.mgateLoss`: MGATE groupwise propensities, SOLO-FTRL weights,
  normalized active weights, effective treatment probability, and estimated loss vectors.
- `Papers.arxiv_2502_17427.mgateGroupProb_stronglyMeasurable`,
  `Papers.arxiv_2502_17427.mgateFtrlWeights_stronglyMeasurable`,
  `Papers.arxiv_2502_17427.mgateWeights_stronglyMeasurable`,
  `Papers.arxiv_2502_17427.mgateDesign_stronglyMeasurable`: causal $\mathcal{F}_t$-strong
  measurability proved from treatment adaptedness.
- `Papers.arxiv_2502_17427.mgate_isClipped`, `Papers.arxiv_2502_17427.mgate_isAdaptiveDesign`:
  clipping and sequential Bernoulli adaptive design packaging.
- `Papers.arxiv_2502_17427.mgate_sleepingExperts_regret_le`,
  `Papers.arxiv_2502_17427.mgate_regret_le_se_add_groupwise`: $15 C^2 h(T)^2 \sqrt{d T}$
  sleeping-experts regret bound and multigroup regret decomposition.

## Source correspondence

Corresponds to `arxiv_version.tex` (Section 4, Algorithm 2
`\label{alg:AMGATE}`, and the sleeping-experts reduction step of `\label{thm:multigroup}`).
The groupwise and full multigroup regret bounds under per-group moment lower bounds are proved
in `Papers.arxiv_2502_17427.MgateRegret`; see `Papers/arxiv_2502_17427/README.md`
(`## Formalization Notes`).
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_17427

section MgateDesign

variable {𝒳 Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}

/-- Cumulative activation count $n_{t+1, i} = \sum_{s = 0}^{t} a_{s, i}$. -/
def groupActiveCount (a : ℕ → Fin d → Bool) (t : ℕ) (i : Fin d) : ℕ :=
  ∑ s ∈ Finset.range (t + 1), if a s i then 1 else 0

/-- Definitional unfolding of `groupActiveCount`. -/
lemma groupActiveCount_def (a : ℕ → Fin d → Bool) (t : ℕ) (i : Fin d) :
    groupActiveCount a t i = ∑ s ∈ Finset.range (t + 1), if a s i then 1 else 0 := by
  rfl

private def groupPriorCount (a : ℕ → Fin d → Bool) (t : ℕ) (i : Fin d) : ℕ :=
  ∑ s ∈ Finset.range t, if a s i then 1 else 0

private lemma groupPriorCount_le (a : ℕ → Fin d → Bool) (t : ℕ) (i : Fin d) :
    groupPriorCount a t i ≤ t := by
  induction t with
  | zero => simp [groupPriorCount]
  | succ n ih => simp only [groupPriorCount, Finset.sum_range_succ] at ih ⊢; split_ifs <;> omega

private def mgateClip (δ x : ℝ) : ℝ :=
  max δ (min (1 - δ) x)

private lemma mgateClip_mem {δ : ℝ} (hδ : δ ≤ 1 - δ) (x : ℝ) :
    mgateClip δ x ∈ Set.Icc δ (1 - δ) :=
  ⟨le_max_left δ _, max_le hδ (min_le_left (1 - δ) x)⟩

private structure MgateState (d : ℕ) where
  pGroup : Fin d → ℝ
  ftrlW : Fin d → ℝ
  w : Fin d → ℝ
  surrHistory : ℕ → Fin d → ℝ

private noncomputable def mgateStateSeq (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) : ℕ → MgateState d
  | 0 =>
      { pGroup := fun _ ↦ 1 / 2
        ftrlW := fun _ ↦ 0
        w := oloToSleepingExpertsWeights (groupActiveIndicator G x 0) (fun _ ↦ 0)
        surrHistory := fun _ _ ↦ 0 }
  | t + 1 =>
      let st := mgateStateSeq G x y c h Z t
      let a := groupActiveIndicator G x t
      let pEff := generalMultigroupProb a st.w st.pGroup
      let ℓt := fun i ↦ if a i then multigroupEstimatedLoss y pEff (st.pGroup i) (Z t) t else 0
      let gt := fun i ↦ if a i then multigroupEstimatedGrad y pEff (st.pGroup i) (Z t) t else 0
      let surrt := oloToSleepingExpertsSurrogateLoss a ℓt st.w
      let surrHist' := Function.update st.surrHistory t surrt
      let ftrlNext := soloFtrlIterate surrHist' (t + 1)
      { pGroup := fun i ↦ if a i then
            let m : ℝ := (groupActiveCount (groupActiveIndicator G x) t i : ℝ)
            mgateClip (1 / h m) (st.pGroup i - (1 / (2 * c ^ 2 * m)) * gt i)
          else st.pGroup i
        ftrlW := ftrlNext
        w := oloToSleepingExpertsWeights (groupActiveIndicator G x (t + 1)) ftrlNext
        surrHistory := surrHist' }

/-- Per-group treatment propensities $p_{t, G}$ maintained by MGATE. -/
noncomputable def mgateGroupProb (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) : Fin d → ℝ :=
  (mgateStateSeq G x y c h Z t).pGroup

/-- Unnormalized SOLO-FTRL weights $w'_t$ maintained by MGATE. -/
noncomputable def mgateFtrlWeights (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) : Fin d → ℝ :=
  (mgateStateSeq G x y c h Z t).ftrlW

/-- Active group aggregation weights $w_{t, \mathrm{eff}}$ maintained by MGATE. -/
noncomputable def mgateWeights (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) : Fin d → ℝ :=
  (mgateStateSeq G x y c h Z t).w

/-- Effective treatment probability $p_{t, \mathrm{eff}}$ of MGATE. -/
noncomputable def mgateDesign (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) : ℝ :=
  generalMultigroupProb (groupActiveIndicator G x t)
    (mgateWeights G x y c h Z t) (mgateGroupProb G x y c h Z t)

/-- Estimated loss vector $\widetilde{\ell}_t$ fed to SOLO-SE by MGATE. -/
noncomputable def mgateLoss (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) (i : Fin d) : ℝ :=
  if groupActiveIndicator G x t i then
    multigroupEstimatedLoss y (mgateDesign G x y c h Z t)
      (mgateGroupProb G x y c h Z t i) (Z t) t
  else 0

@[simp]
lemma mgateGroupProb_zero (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) :
    mgateGroupProb G x y c h Z 0 = fun _ ↦ 1 / 2 := by
  rfl

/-- Successor step unfolding of `mgateGroupProb`. -/
lemma mgateGroupProb_succ (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) :
    mgateGroupProb G x y c h Z (t + 1) = fun i ↦
      if groupActiveIndicator G x t i then
        let m : ℝ := (groupActiveCount (groupActiveIndicator G x) t i : ℝ)
        max (1 / h m) (min (1 - 1 / h m) (mgateGroupProb G x y c h Z t i -
          (1 / (2 * c ^ 2 * m)) * multigroupEstimatedGrad y
            (mgateDesign G x y c h Z t) (mgateGroupProb G x y c h Z t i) (Z t) t))
      else mgateGroupProb G x y c h Z t i := by
  ext i
  by_cases hai : groupActiveIndicator G x t i = true
  · simp [mgateGroupProb, mgateStateSeq, mgateClip, mgateDesign, mgateWeights, hai]
  · simp [mgateGroupProb, mgateStateSeq, hai]

/-- Definitional unfolding of `mgateGroupProb`. -/
lemma mgateGroupProb_def (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) :
    mgateGroupProb G x y c h Z t =
      match t with
      | 0 => fun _ ↦ 1 / 2
      | k + 1 => fun i ↦
          if groupActiveIndicator G x k i then
            let m : ℝ := (groupActiveCount (groupActiveIndicator G x) k i : ℝ)
            max (1 / h m) (min (1 - 1 / h m) (mgateGroupProb G x y c h Z k i -
              (1 / (2 * c ^ 2 * m)) * multigroupEstimatedGrad y
                (mgateDesign G x y c h Z k) (mgateGroupProb G x y c h Z k i) (Z k) k))
          else mgateGroupProb G x y c h Z k i := by
  cases t with
  | zero => rfl
  | succ k => exact mgateGroupProb_succ G x y c h Z k

/-- Definitional unfolding of `mgateWeights`. -/
lemma mgateWeights_def (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) :
    mgateWeights G x y c h Z t =
      oloToSleepingExpertsWeights (groupActiveIndicator G x t)
        (mgateFtrlWeights G x y c h Z t) := by
  cases t <;> rfl

/-- Definitional unfolding of `mgateDesign`. -/
lemma mgateDesign_def (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) :
    mgateDesign G x y c h Z t =
      generalMultigroupProb (groupActiveIndicator G x t)
        (mgateWeights G x y c h Z t) (mgateGroupProb G x y c h Z t) := by
  rfl

/-- Definitional unfolding of `mgateLoss`. -/
lemma mgateLoss_def (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) (i : Fin d) :
    mgateLoss G x y c h Z t i =
      if groupActiveIndicator G x t i then
        multigroupEstimatedLoss y (mgateDesign G x y c h Z t)
          (mgateGroupProb G x y c h Z t i) (Z t) t
      else 0 := by
  rfl

private lemma mgateState_surrHistory_eq (G : Fin d → Set 𝒳) (x : ℕ → 𝒳)
    (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) :
    ∀ s < t, (mgateStateSeq G x y c h Z t).surrHistory s =
      oloToSleepingExpertsSurrogateLoss (groupActiveIndicator G x s)
        (mgateLoss G x y c h Z s) (mgateWeights G x y c h Z s) := by
  induction t with
  | zero => intro s hs; omega
  | succ k ih =>
      intro s hs
      dsimp only [mgateStateSeq]
      by_cases hsk : s = k
      · subst hsk; simp only [Function.update_self]; rfl
      · rw [Function.update_of_ne hsk]
        exact ih s (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hs) hsk)

/-- Causal characterization of `mgateFtrlWeights` as the SOLO-FTRL iterate on the surrogate
losses. -/
lemma mgateFtrlWeights_def (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) :
    mgateFtrlWeights G x y c h Z t =
      soloFtrlIterate (fun s ↦ oloToSleepingExpertsSurrogateLoss
        (groupActiveIndicator G x s) (mgateLoss G x y c h Z s)
        (mgateWeights G x y c h Z s)) t := by
  cases t with
  | zero => ext i; exact (soloFtrlIterate_zero _ i).symm
  | succ k =>
      ext i
      let surr : ℕ → Fin d → ℝ := fun s ↦ oloToSleepingExpertsSurrogateLoss
        (groupActiveIndicator G x s) (mgateLoss G x y c h Z s) (mgateWeights G x y c h Z s)
      let histRaw : ℕ → Fin d → ℝ := (mgateStateSeq G x y c h Z (k + 1)).surrHistory
      change soloFtrlIterate histRaw (k + 1) i = soloFtrlIterate surr (k + 1) i
      have hagree : ∀ s ∈ Finset.range (k + 1), histRaw s = surr s := fun s hs ↦
        mgateState_surrHistory_eq G x y c h Z (k + 1) s (Finset.mem_range.mp hs)
      rw [soloFtrlIterate_def, soloFtrlIterate_def]
      have hq_eq : (∑ s ∈ Finset.range (k + 1), ‖WithLp.toLp 2 (histRaw s)‖ ^ 2) =
          ∑ s ∈ Finset.range (k + 1), ‖WithLp.toLp 2 (surr s)‖ ^ 2 :=
        Finset.sum_congr rfl fun s hs ↦ by rw [hagree s hs]
      have hL_eq : (∑ s ∈ Finset.range (k + 1), histRaw s i) =
          ∑ s ∈ Finset.range (k + 1), surr s i :=
        Finset.sum_congr rfl fun s hs ↦ by rw [hagree s hs]
      simp only [hq_eq, hL_eq]

@[simp]
lemma mgateFtrlWeights_zero (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) :
    mgateFtrlWeights G x y c h Z 0 = fun _ ↦ 0 := by
  rfl

private lemma mgateWeights_prop (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) :
    (∀ i, 0 ≤ mgateWeights G x y c h Z t i) ∧
    (∀ i, groupActiveIndicator G x t i = false → mgateWeights G x y c h Z t i = 0) ∧
    ((∃ i, groupActiveIndicator G x t i = true) →
      ∑ i : Fin d, mgateWeights G x y c h Z t i = 1) := by
  rw [mgateWeights_def]
  refine ⟨fun i ↦ oloToSleepingExpertsWeights_nonneg (fun j ↦ ?_) i,
    fun i hi ↦ oloToSleepingExpertsWeights_eq_zero_of_not_active _ hi,
    fun ha ↦ sum_oloToSleepingExpertsWeights_eq_one _ ha⟩
  rw [mgateFtrlWeights_def]
  exact soloFtrlIterate_nonneg _ t j

private lemma mgateGroupProb_inv (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) {h : ℝ → ℝ} (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s)
    (Z : ℕ → Bool) (t : ℕ) (i : Fin d) :
    let n := groupPriorCount (groupActiveIndicator G x) t i
    (n = 0 ∧ mgateGroupProb G x y c h Z t i = 1 / 2) ∨
    (1 ≤ n ∧ 1 / h (n : ℝ) ≤ mgateGroupProb G x y c h Z t i ∧
      mgateGroupProb G x y c h Z t i ≤ 1 - 1 / h (n : ℝ)) := by
  induction t with
  | zero => left; simp [groupPriorCount, mgateGroupProb, mgateStateSeq]
  | succ k ih =>
      have hn_succ : groupPriorCount (groupActiveIndicator G x) (k + 1) i =
          groupPriorCount (groupActiveIndicator G x) k i +
            (if groupActiveIndicator G x k i then 1 else 0) := by
        simp only [groupPriorCount, Finset.sum_range_succ]
      by_cases hak : groupActiveIndicator G x k i = true
      · right
        have hm_eq : groupActiveCount (groupActiveIndicator G x) k i =
            groupPriorCount (groupActiveIndicator G x) (k + 1) i := by
          simp only [groupActiveCount, groupPriorCount, Finset.sum_range_succ]
        have hm_pos : 1 ≤ groupPriorCount (groupActiveIndicator G x) (k + 1) i := by
          rw [hn_succ, hak]; simp
        have hm_ge1 : (1 : ℝ) ≤ (groupPriorCount (groupActiveIndicator G x) (k + 1) i : ℝ) :=
          Nat.one_le_cast.mpr hm_pos
        have hδ_le : 1 / h (groupPriorCount (groupActiveIndicator G x) (k + 1) i : ℝ) ≤
            1 - 1 / h (groupPriorCount (groupActiveIndicator G x) (k + 1) i : ℝ) := by
          have hle := one_div_le_one_div_of_le (by norm_num) (le_of_lt (hh_gt2 _ hm_ge1))
          linarith
        have hmem := mgateClip_mem hδ_le
          (mgateGroupProb G x y c h Z k i -
            (1 / (2 * c ^ 2 * (groupActiveCount (groupActiveIndicator G x) k i : ℝ))) *
              multigroupEstimatedGrad y (mgateDesign G x y c h Z k)
                (mgateGroupProb G x y c h Z k i) (Z k) k)
        rw [mgateGroupProb_succ]; dsimp only; simp only [hak, ↓reduceIte, hm_eq] at hmem ⊢
        exact ⟨hm_pos, hmem.1, hmem.2⟩
      · have hak_f : groupActiveIndicator G x k i = false := Bool.eq_false_iff.mpr hak
        have hn_eq : groupPriorCount (groupActiveIndicator G x) (k + 1) i =
            groupPriorCount (groupActiveIndicator G x) k i := by rw [hn_succ, hak_f]; simp
        have hp_eq : mgateGroupProb G x y c h Z (k + 1) i = mgateGroupProb G x y c h Z k i := by
          rw [mgateGroupProb_succ]; simp [hak_f]
        rw [hn_eq, hp_eq]; exact ih

private lemma mgateGroupProb_clipped_at (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) {h : ℝ → ℝ} (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s)
    (hh_mono : StrictMonoOn h (Set.Ici 1)) (Z : ℕ → Bool) (t : ℕ) (i : Fin d)
    {M : ℝ} (hM_ge1 : 1 ≤ M)
    (hprior_le : (groupPriorCount (groupActiveIndicator G x) t i : ℝ) ≤ M) :
    1 / h M ≤ mgateGroupProb G x y c h Z t i ∧ mgateGroupProb G x y c h Z t i ≤ 1 - 1 / h M := by
  rcases mgateGroupProb_inv G x y c hh_gt2 Z t i with ⟨_, hp_half⟩ | ⟨hn1, hlo, hhi⟩
  · rw [hp_half]
    have hle := one_div_le_one_div_of_le (by norm_num) (le_of_lt (hh_gt2 M hM_ge1))
    constructor <;> linarith
  · have hn_ge1 : (1 : ℝ) ≤ (groupPriorCount (groupActiveIndicator G x) t i : ℝ) :=
      Nat.one_le_cast.mpr hn1
    have hhn_pos : 0 < h (groupPriorCount (groupActiveIndicator G x) t i : ℝ) := by
      have := hh_gt2 _ hn_ge1; linarith
    have hinv_le := one_div_le_one_div_of_le hhn_pos (hh_mono.monotoneOn hn_ge1 hM_ge1 hprior_le)
    exact ⟨hinv_le.trans hlo, hhi.trans (by linarith)⟩

private lemma mgate_stronglyMeasurable_all {ℱ : Filtration ℕ m0} (G : Fin d → Set 𝒳)
    (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ) {Z : ℕ → Ω → Bool}
    (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) (t : ℕ) :
    (∀ i, StronglyMeasurable[ℱ t] (fun ω ↦ mgateGroupProb G x y c h (fun s ↦ Z s ω) t i)) ∧
    (∀ i, StronglyMeasurable[ℱ t]
      (fun ω ↦ mgateFtrlWeights G x y c h (fun s ↦ Z s ω) t i)) ∧
    (∀ i, StronglyMeasurable[ℱ t] (fun ω ↦ mgateWeights G x y c h (fun s ↦ Z s ω) t i)) ∧
    StronglyMeasurable[ℱ t] (fun ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      cases t with
      | zero =>
          refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
          · simp only [mgateGroupProb_zero]; exact stronglyMeasurable_const
          · simp only [mgateFtrlWeights_zero]; exact stronglyMeasurable_const
          · simp only [mgateWeights_def, mgateFtrlWeights_zero]; exact stronglyMeasurable_const
          · simp only [mgateDesign_def, mgateWeights_def, mgateFtrlWeights_zero,
              mgateGroupProb_zero]
            exact stronglyMeasurable_const
      | succ k =>
          have ih_le := fun s (hs : s ≤ k) ↦ ih s (Nat.lt_succ_of_le hs)
          have hp_succ : ∀ i, StronglyMeasurable[ℱ (k + 1)]
              (fun ω ↦ mgateGroupProb G x y c h (fun s ↦ Z s ω) (k + 1) i) := fun i ↦ by
            have hp_k := ((ih_le k le_rfl).1 i).mono (ℱ.mono (Nat.le_succ k))
            have hd_k := (ih_le k le_rfl).2.2.2.mono (ℱ.mono (Nat.le_succ k))
            simp_rw [mgateGroupProb_succ]
            by_cases hai : groupActiveIndicator G x k i = true
            · simp only [hai, ↓reduceIte]
              simp_rw [multigroupEstimatedGrad_def]
              let _ : MeasurableSpace Ω := ℱ (k + 1)
              have hg_m : StronglyMeasurable fun ω ↦
                  if Z k ω = true then -(y k true ^ 2 / (mgateDesign G x y c h (fun s ↦ Z s ω) k *
                    mgateGroupProb G x y c h (fun s ↦ Z s ω) k i ^ 2))
                  else y k false ^ 2 / ((1 - mgateDesign G x y c h (fun s ↦ Z s ω) k) *
                    (1 - mgateGroupProb G x y c h (fun s ↦ Z s ω) k i) ^ 2) :=
                StronglyMeasurable.ite (hZ k (measurableSet_singleton true))
                  (stronglyMeasurable_const.div (hd_k.mul (hp_k.pow 2))).neg
                  (stronglyMeasurable_const.div
                    ((stronglyMeasurable_const.sub hd_k).mul
                      ((stronglyMeasurable_const.sub hp_k).pow 2)))
              exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf
                (hp_k.sub (stronglyMeasurable_const.mul hg_m)))
            · simp only [hai]; exact hp_k
          let surr : ℕ → Ω → Fin d → ℝ := fun s ω j ↦ oloToSleepingExpertsSurrogateLoss
            (groupActiveIndicator G x s) (mgateLoss G x y c h (fun r ↦ Z r ω) s)
            (mgateWeights G x y c h (fun r ↦ Z r ω) s) j
          have hsurr_m : ∀ s ∈ Finset.range (k + 1), ∀ j,
              StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ surr s ω j) := fun s hs j ↦ by
            have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            have hk_mono := ℱ.mono (le_trans hs_le (Nat.le_succ k))
            have hloss_m : ∀ r, StronglyMeasurable[ℱ (k + 1)]
                (fun ω ↦ mgateLoss G x y c h (fun u ↦ Z u ω) s r) := fun r ↦ by
              simp_rw [mgateLoss_def]
              by_cases har : groupActiveIndicator G x s r = true
              · simp only [har, ↓reduceIte]; simp_rw [multigroupEstimatedLoss_def]
                have hd_s := (ih_le s hs_le).2.2.2.mono hk_mono
                have hp_s := ((ih_le s hs_le).1 r).mono hk_mono
                have hZs : MeasurableSet[ℱ (k + 1)] {ω | Z s ω = true} :=
                  ℱ.mono (Nat.succ_le_succ hs_le) _ (hZ s (measurableSet_singleton true))
                let _ : MeasurableSpace Ω := ℱ (k + 1)
                exact StronglyMeasurable.ite hZs (stronglyMeasurable_const.div (hd_s.mul hp_s))
                  (stronglyMeasurable_const.div
                    ((stronglyMeasurable_const.sub hd_s).mul (stronglyMeasurable_const.sub hp_s)))
              · simp only [har]; exact stronglyMeasurable_const
            have hw_s : ∀ r, StronglyMeasurable[ℱ (k + 1)]
                (fun ω ↦ mgateWeights G x y c h (fun u ↦ Z u ω) s r) :=
              fun r ↦ ((ih_le s hs_le).2.2.1 r).mono hk_mono
            dsimp only [surr]; simp_rw [oloToSleepingExpertsSurrogateLoss_def]
            by_cases haj : groupActiveIndicator G x s j = true
            · simp only [haj, ↓reduceIte]
              exact (hloss_m j).sub
                (Finset.stronglyMeasurable_fun_sum _ fun r _ ↦ (hloss_m r).mul (hw_s r))
            · simp only [haj]; exact stronglyMeasurable_const
          have hftrl_succ : ∀ i, StronglyMeasurable[ℱ (k + 1)]
              (fun ω ↦ mgateFtrlWeights G x y c h (fun s ↦ Z s ω) (k + 1) i) := fun i ↦ by
            simp_rw [mgateFtrlWeights_def, soloFtrlIterate_def, PiLp.norm_sq_eq_of_L2,
              Real.norm_eq_abs, sq_abs]
            let _ : MeasurableSpace Ω := ℱ (k + 1)
            have hq_m : StronglyMeasurable fun ω ↦ ∑ s ∈ Finset.range (k + 1),
                ∑ j : Fin d, surr s ω j ^ 2 :=
              Finset.stronglyMeasurable_fun_sum _ fun s hs ↦
                Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hsurr_m s hs j).pow 2
            have hL_m : StronglyMeasurable fun ω ↦ ∑ s ∈ Finset.range (k + 1), surr s ω i :=
              Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ hsurr_m s hs i
            have hsqrt_m : StronglyMeasurable fun ω ↦
                Real.sqrt (∑ s ∈ Finset.range (k + 1), ∑ j : Fin d, surr s ω j ^ 2) :=
              Real.continuous_sqrt.comp_stronglyMeasurable hq_m
            exact StronglyMeasurable.ite (hq_m.measurable (measurableSet_singleton 0))
              stronglyMeasurable_const
              (stronglyMeasurable_const.sup (hL_m.neg.div hsqrt_m))
          have hw_succ : ∀ i, StronglyMeasurable[ℱ (k + 1)]
              (fun ω ↦ mgateWeights G x y c h (fun s ↦ Z s ω) (k + 1) i) := fun i ↦ by
            simp_rw [mgateWeights_def, oloToSleepingExpertsWeights_def]
            let denom : Ω → ℝ := fun ω ↦ ∑ j : Fin d,
              if groupActiveIndicator G x (k + 1) j then
                mgateFtrlWeights G x y c h (fun s ↦ Z s ω) (k + 1) j else 0
            have hdenom_m : StronglyMeasurable[ℱ (k + 1)] denom :=
              Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ by
                by_cases haj : groupActiveIndicator G x (k + 1) j = true
                · simp only [haj, ↓reduceIte]; exact hftrl_succ j
                · simp only [haj]; exact stronglyMeasurable_const
            by_cases hai : groupActiveIndicator G x (k + 1) i = true
            · simp only [hai, not_true_eq_false, ↓reduceIte]
              let _ : MeasurableSpace Ω := ℱ (k + 1)
              exact StronglyMeasurable.ite (hdenom_m.measurable (measurableSet_singleton 0)).compl
                ((hftrl_succ i).div hdenom_m) stronglyMeasurable_const
            · simp only [hai, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
              exact stronglyMeasurable_const
          have hd_succ : StronglyMeasurable[ℱ (k + 1)]
              (fun ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) (k + 1)) := by
            simp_rw [mgateDesign_def, generalMultigroupProb_def]
            by_cases ha : ∃ i, groupActiveIndicator G x (k + 1) i = true
            · simp only [ha, ↓reduceIte, multigroupEffectiveProb_def]
              refine Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_
              by_cases haj : groupActiveIndicator G x (k + 1) j = true
              · simp only [haj, ↓reduceIte]; exact (hw_succ j).mul (hp_succ j)
              · simp only [haj]; exact stronglyMeasurable_const
            · simp only [ha, ↓reduceIte]; exact stronglyMeasurable_const
          exact ⟨hp_succ, hftrl_succ, hw_succ, hd_succ⟩

/-- Causal $\mathcal{F}_t$-strong measurability of MGATE groupwise propensities. -/
lemma mgateGroupProb_stronglyMeasurable {ℱ : Filtration ℕ m0} (G : Fin d → Set 𝒳) (x : ℕ → 𝒳)
    (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ) {Z : ℕ → Ω → Bool}
    (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) (t : ℕ) (i : Fin d) :
    StronglyMeasurable[ℱ t] (fun ω ↦ mgateGroupProb G x y c h (fun s ↦ Z s ω) t i) :=
  (mgate_stronglyMeasurable_all G x y c h hZ t).1 i

/-- Causal $\mathcal{F}_t$-strong measurability of MGATE SOLO-FTRL weights. -/
lemma mgateFtrlWeights_stronglyMeasurable {ℱ : Filtration ℕ m0} (G : Fin d → Set 𝒳) (x : ℕ → 𝒳)
    (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ) {Z : ℕ → Ω → Bool}
    (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) (t : ℕ) (i : Fin d) :
    StronglyMeasurable[ℱ t] (fun ω ↦ mgateFtrlWeights G x y c h (fun s ↦ Z s ω) t i) :=
  (mgate_stronglyMeasurable_all G x y c h hZ t).2.1 i

/-- Causal $\mathcal{F}_t$-strong measurability of MGATE active group weights. -/
lemma mgateWeights_stronglyMeasurable {ℱ : Filtration ℕ m0} (G : Fin d → Set 𝒳) (x : ℕ → 𝒳)
    (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ) {Z : ℕ → Ω → Bool}
    (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) (t : ℕ) (i : Fin d) :
    StronglyMeasurable[ℱ t] (fun ω ↦ mgateWeights G x y c h (fun s ↦ Z s ω) t i) :=
  (mgate_stronglyMeasurable_all G x y c h hZ t).2.2.1 i

/-- Causal $\mathcal{F}_t$-strong measurability of MGATE effective treatment probabilities. -/
lemma mgateDesign_stronglyMeasurable {ℱ : Filtration ℕ m0} (G : Fin d → Set 𝒳) (x : ℕ → 𝒳)
    (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ) {Z : ℕ → Ω → Bool}
    (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) :=
  (mgate_stronglyMeasurable_all G x y c h hZ t).2.2.2

/-- MGATE produces an $h$-clipped treatment probability at every round. -/
theorem mgate_isClipped (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (c : ℝ) {h : ℝ → ℝ} (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s)
    (hh_mono : StrictMonoOn h (Set.Ici 1)) (Z : ℕ → Ω → Bool) :
    IsClippedDesign h (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) := by
  rw [isClippedDesign_def]
  intro t ω
  have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hw := mgateWeights_prop G x y c h (fun s ↦ Z s ω) t
  have hw_act : (∃ i, groupActiveIndicator G x t i = true) →
      (∑ i : Fin d, if groupActiveIndicator G x t i then
        mgateWeights G x y c h (fun s ↦ Z s ω) t i else 0) = 1 := fun ha ↦ by
    rw [← hw.2.2 ha]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hai : groupActiveIndicator G x t i
    · simp [hw.2.1 i hai]
    · simp
  exact generalMultigroupProb_clipped (le_of_lt (hh_gt2 _ ht1)) hw.1 hw_act fun i _ ↦
    mgateGroupProb_clipped_at G x y c hh_gt2 hh_mono (fun s ↦ Z s ω) t i ht1
      (le_trans (Nat.cast_le.mpr (groupPriorCount_le _ t i)) (by linarith))

/-- Packaging MGATE as an `IsAdaptiveDesign` whenever each treatment indicator $Z_t$ is
$\mathcal{F}_{t+1}$-measurable with conditional expectation `mgateDesign` given
$\mathcal{F}_t$. -/
theorem mgate_isAdaptiveDesign {ℱ : Filtration ℕ m0} {P : Measure Ω}
    (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ) (c : ℝ) {h : ℝ → ℝ}
    (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s) (hh_mono : StrictMonoOn h (Set.Ici 1))
    {Z : ℕ → Ω → Bool} (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hcond : ∀ t : ℕ,
      P[{ω | Z t ω = true}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
        fun ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) :
    IsAdaptiveDesign ℱ P (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) Z := by
  have hclip := mgate_isClipped G x y c hh_gt2 hh_mono Z
  rw [isClippedDesign_def] at hclip
  refine ⟨mgateDesign_stronglyMeasurable G x y c h hZ, ?_, hZ, hcond⟩
  intro t ω
  have hh_pos : 0 < h ((t : ℝ) + 1) := by linarith [hh_gt2 _ (by linarith : (1 : ℝ) ≤ t + 1)]
  have hinv_pos : 0 < 1 / h ((t : ℝ) + 1) := one_div_pos.mpr hh_pos
  have hb := hclip t ω
  exact ⟨lt_of_lt_of_le hinv_pos hb.1, lt_of_le_of_lt hb.2 (by linarith)⟩

/-- Sleeping-experts regret bound for MGATE:
$\mathbb{E}[\mathrm{RegSE}_T] \le 15 C^2 h(T)^2 \sqrt{d T}$. -/
theorem mgate_sleepingExperts_regret_le {P : Measure Ω} [IsProbabilityMeasure P] [NeZero d]
    {ℱ : Filtration ℕ m0} {G : Fin d → Set 𝒳} {x : ℕ → 𝒳} {y : ℕ → Bool → ℝ}
    {c C : ℝ} {h : ℝ → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) Z)
    (hC : 0 ≤ C) (hy_bdd : ∀ t b, |y t b| ≤ C)
    (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s) (hh_mono : StrictMonoOn h (Set.Ici 1))
    {T : ℕ} (hT : 0 < T) :
    ∫ ω, sleepingExpertsRegret (groupActiveIndicator G x)
      (fun t i ↦ mgateLoss G x y c h (fun s ↦ Z s ω) t i)
      (fun t i ↦ mgateWeights G x y c h (fun s ↦ Z s ω) t i) T ∂P ≤
      15 * C ^ 2 * h (T : ℝ) ^ 2 * Real.sqrt ((d : ℝ) * T) := by
  have hZ := hD.treatment_measurable
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hhT_gt2 : 2 < h (T : ℝ) := hh_gt2 (T : ℝ) hT_ge1
  have hhT_pos : 0 < h (T : ℝ) := by linarith
  have hM0 : 0 ≤ C ^ 2 * h (T : ℝ) ^ 2 := by positivity
  have hloss_bdd : ∀ t < T, ∀ ω i,
      |mgateLoss G x y c h (fun s ↦ Z s ω) t i| ≤ C ^ 2 * h (T : ℝ) ^ 2 := by
    intro t ht ω i
    rw [mgateLoss_def]
    split_ifs with hai
    · have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hht_pos : 0 < h ((t : ℝ) + 1) := by linarith [hh_gt2 _ ht1]
      have hinv := one_div_le_one_div_of_le hht_pos
        (hh_mono.monotoneOn ht1 hT_ge1 (by exact_mod_cast Nat.succ_le_of_lt ht))
      have he_all := mgate_isClipped G x y c hh_gt2 hh_mono Z
      rw [isClippedDesign_def] at he_all
      have he_c := he_all t ω
      have heff_lo : 1 / h (T : ℝ) ≤ mgateDesign G x y c h (fun s ↦ Z s ω) t :=
        hinv.trans he_c.1
      have heff_hi : mgateDesign G x y c h (fun s ↦ Z s ω) t ≤ 1 - 1 / h (T : ℝ) :=
        he_c.2.trans (by linarith)
      have hg_c := mgateGroupProb_clipped_at G x y c hh_gt2 hh_mono (fun s ↦ Z s ω) t i hT_ge1
        (le_trans (Nat.cast_le.mpr (groupPriorCount_le _ t i)) (by exact_mod_cast le_of_lt ht))
      have hinv0 : 0 < 1 / h (T : ℝ) := one_div_pos.mpr hhT_pos
      exact abs_multigroupEstimatedLoss_le hC (hy_bdd t true) (hy_bdd t false) hhT_pos
        (hD.prob_pos t ω) (hD.one_sub_prob_pos t ω) heff_lo heff_hi
        (lt_of_lt_of_le hinv0 hg_c.1) (by linarith [hg_c.2]) hg_c.1 hg_c.2 (Z t ω)
    · rw [abs_zero]; exact hM0
  let a := groupActiveIndicator G x
  have hpt : ∀ ω, sleepingExpertsRegret a (fun t i ↦ mgateLoss G x y c h (fun s ↦ Z s ω) t i)
      (fun t i ↦ mgateWeights G x y c h (fun s ↦ Z s ω) t i) T ≤
      15 * C ^ 2 * h (T : ℝ) ^ 2 * Real.sqrt ((d : ℝ) * T) := fun ω ↦ by
    let ℓ := fun t i ↦ mgateLoss G x y c h (fun s ↦ Z s ω) t i
    let w := fun t i ↦ mgateFtrlWeights G x y c h (fun s ↦ Z s ω) t i
    let v := fun t i ↦ mgateWeights G x y c h (fun s ↦ Z s ω) t i
    let surr := fun t i ↦ oloToSleepingExpertsSurrogateLoss (a t) (ℓ t) (v t) i
    have hv_eq : v = fun t ↦ oloToSleepingExpertsWeights (a t) (w t) := by
      ext t i; exact congrFun (mgateWeights_def G x y c h (fun s ↦ Z s ω) t) i
    have hw_eq : w = soloFtrlIterate surr := by
      ext t i; exact congrFun (mgateFtrlWeights_def G x y c h (fun s ↦ Z s ω) t) i
    have hw_nn : ∀ t i, 0 ≤ w t i := fun t i ↦ by rw [hw_eq]; exact soloFtrlIterate_nonneg _ t i
    have hse_eq : sleepingExpertsRegret a ℓ v T =
        sSup (Set.range fun i : Fin d ↦ oloRegret surr w T (Pi.single i (1 : ℝ))) := by
      have hse := sleepingExpertsRegret_oloToSleepingExperts_eq a ℓ w hw_nn T
      dsimp only at hse
      have hv_pt : ∀ t, oloToSleepingExpertsWeights (a t) (w t) = v t := fun t ↦
        (congrFun hv_eq t).symm
      simpa only [hv_pt] using hse
    rw [hse_eq]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    let M2 : ℝ := 2 * C ^ 2 * h (T : ℝ) ^ 2 * Real.sqrt (d : ℝ)
    have hM2_nn : 0 ≤ M2 := by positivity
    have hsurr_norm : ∀ t < T, ‖WithLp.toLp 2 (surr t)‖ ≤ M2 := fun t ht ↦ by
      have hℓ_norm : ‖ℓ t‖ ≤ C ^ 2 * h (T : ℝ) ^ 2 := by
        rw [pi_norm_le_iff_of_nonneg hM0]; intro j; exact hloss_bdd t ht ω j
      have hv_nn : ∀ j, 0 ≤ v t j := (mgateWeights_prop G x y c h (fun s ↦ Z s ω) t).1
      have hv_sum : ∑ j : Fin d, v t j ≤ 1 := by
        rw [hv_eq]; exact sum_oloToSleepingExpertsWeights_le_one (w t)
      have hsq : ‖WithLp.toLp 2 (surr t)‖ ^ 2 ≤ M2 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc
          ∑ j : Fin d, ‖(WithLp.toLp 2 (surr t)) j‖ ^ 2
            = ∑ j : Fin d, |surr t j| ^ 2 := by simp [Real.norm_eq_abs]
          _ ≤ ∑ _j : Fin d, (2 * (C ^ 2 * h (T : ℝ) ^ 2)) ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hj := (abs_oloToSleepingExpertsSurrogateLoss_le
                  (a := a t) hv_nn hv_sum j).trans
                  (mul_le_mul_of_nonneg_left hℓ_norm (by norm_num))
                exact pow_le_pow_left₀ (abs_nonneg _) hj 2
          _ = M2 ^ 2 := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, M2]
                calc
                  (d : ℝ) * (2 * (C ^ 2 * h (T : ℝ) ^ 2)) ^ 2
                    = (2 * C ^ 2 * h (T : ℝ) ^ 2) ^ 2 * (d : ℝ) := by ring
                  _ = (2 * C ^ 2 * h (T : ℝ) ^ 2) ^ 2 * Real.sqrt (d : ℝ) ^ 2 := by
                        rw [Real.sq_sqrt (Nat.cast_nonneg d)]
                  _ = (2 * C ^ 2 * h (T : ℝ) ^ 2 * Real.sqrt (d : ℝ)) ^ 2 := by ring
      exact le_of_sq_le_sq hsq hM2_nn
    have hsingle_nn : ∀ j, 0 ≤ (Pi.single i (1 : ℝ) : Fin d → ℝ) j := fun j ↦ by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    have hsingle_sq : ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin d → ℝ)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Pi.single_apply, Real.norm_eq_abs]
    have hsolo := soloFtrl_regret_le hM2_nn hsurr_norm hsingle_nn
    rw [← hw_eq, hsingle_sq] at hsolo
    have h15 : (1 + 6.25 : ℝ) * M2 * Real.sqrt T ≤
        15 * C ^ 2 * h (T : ℝ) ^ 2 * Real.sqrt ((d : ℝ) * T) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d)]
      have : 0 ≤ C ^ 2 * h (T : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.sqrt T := by positivity
      dsimp only [M2]
      nlinarith
    exact hsolo.trans h15
  have hloss_m : ∀ t ∈ Finset.range T, ∀ j,
      StronglyMeasurable[ℱ T] (fun ω ↦ mgateLoss G x y c h (fun s ↦ Z s ω) t j) :=
    fun t ht j ↦ by
      have ht_lt : t < T := Finset.mem_range.mp ht
      simp_rw [mgateLoss_def]
      by_cases haj : groupActiveIndicator G x t j = true
      · simp only [haj, ↓reduceIte]; simp_rw [multigroupEstimatedLoss_def]
        have hd_m := (mgateDesign_stronglyMeasurable G x y c h hZ t).mono
          (ℱ.mono (le_of_lt ht_lt))
        have hp_m := (mgateGroupProb_stronglyMeasurable G x y c h hZ t j).mono
          (ℱ.mono (le_of_lt ht_lt))
        have hZt : MeasurableSet[ℱ T] {ω | Z t ω = true} :=
          ℱ.mono (Nat.succ_le_of_lt ht_lt) _ (hZ t (measurableSet_singleton true))
        let _ : MeasurableSpace Ω := ℱ T
        exact StronglyMeasurable.ite hZt (stronglyMeasurable_const.div (hd_m.mul hp_m))
          (stronglyMeasurable_const.div
            ((stronglyMeasurable_const.sub hd_m).mul (stronglyMeasurable_const.sub hp_m)))
      · simp only [haj]; exact stronglyMeasurable_const
  have hw_m : ∀ t ∈ Finset.range T, ∀ j,
      StronglyMeasurable[ℱ T] (fun ω ↦ mgateWeights G x y c h (fun s ↦ Z s ω) t j) :=
    fun t ht j ↦ (mgateWeights_stronglyMeasurable G x y c h hZ t j).mono
      (ℱ.mono (le_of_lt (Finset.mem_range.mp ht)))
  have hse_m : StronglyMeasurable[ℱ T] (fun ω ↦ sleepingExpertsRegret a
      (fun t i ↦ mgateLoss G x y c h (fun s ↦ Z s ω) t i)
      (fun t i ↦ mgateWeights G x y c h (fun s ↦ Z s ω) t i) T) := by
    have heq : (fun ω ↦ sleepingExpertsRegret a
          (fun t i ↦ mgateLoss G x y c h (fun s ↦ Z s ω) t i)
          (fun t i ↦ mgateWeights G x y c h (fun s ↦ Z s ω) t i) T) =
        fun ω ↦ ⨆ i : Fin d, ∑ t ∈ Finset.range T, if a t i then
          ((∑ j : Fin d, mgateLoss G x y c h (fun s ↦ Z s ω) t j *
            mgateWeights G x y c h (fun s ↦ Z s ω) t j) -
            mgateLoss G x y c h (fun s ↦ Z s ω) t i) else 0 := by
      ext ω; rw [sleepingExpertsRegret_def]
      let f : Fin d → ℝ := fun i ↦ ∑ t ∈ Finset.range T, if a t i then
        ((∑ j : Fin d, mgateLoss G x y c h (fun s ↦ Z s ω) t j *
          mgateWeights G x y c h (fun s ↦ Z s ω) t j) -
          mgateLoss G x y c h (fun s ↦ Z s ω) t i) else 0
      exact le_antisymm
        (csSup_le (Set.range_nonempty _)
          (by rintro _ ⟨i, rfl⟩; exact le_ciSup (Finite.bddAbove_range f) i))
        (ciSup_le fun i ↦ le_csSup (Set.Finite.bddAbove (Set.finite_range f)) ⟨i, rfl⟩)
    rw [heq]
    refine Measurable.stronglyMeasurable (Measurable.iSup fun i ↦ ?_)
    refine (Finset.stronglyMeasurable_fun_sum _ fun t ht ↦ ?_).measurable
    by_cases hai : a t i = true
    · simp only [hai, ↓reduceIte]
      exact (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        (hloss_m t ht j).mul (hw_m t ht j)).sub (hloss_m t ht i)
    · simp only [hai]; exact stronglyMeasurable_const
  have hse_int : Integrable (fun ω ↦ sleepingExpertsRegret a
      (fun t i ↦ mgateLoss G x y c h (fun s ↦ Z s ω) t i)
      (fun t i ↦ mgateWeights G x y c h (fun s ↦ Z s ω) t i) T) P :=
    hD.integrable_of_bounded hse_m (B := (T : ℝ) * (2 * (C ^ 2 * h (T : ℝ) ^ 2))) fun ω ↦ by
      have hdot : ∀ t < T, |∑ j : Fin d, mgateLoss G x y c h (fun s ↦ Z s ω) t j *
          mgateWeights G x y c h (fun s ↦ Z s ω) t j| ≤ C ^ 2 * h (T : ℝ) ^ 2 := fun t ht ↦ by
        have hw_nn := (mgateWeights_prop G x y c h (fun s ↦ Z s ω) t).1
        have hw_sum : ∑ j : Fin d, mgateWeights G x y c h (fun s ↦ Z s ω) t j ≤ 1 := by
          rw [mgateWeights_def]; exact sum_oloToSleepingExpertsWeights_le_one _
        calc
          |∑ j : Fin d, mgateLoss G x y c h (fun s ↦ Z s ω) t j *
              mgateWeights G x y c h (fun s ↦ Z s ω) t j|
            ≤ ∑ j : Fin d, |mgateLoss G x y c h (fun s ↦ Z s ω) t j| *
                mgateWeights G x y c h (fun s ↦ Z s ω) t j := by
                refine (Finset.abs_sum_le_sum_abs (fun j ↦
                  mgateLoss G x y c h (fun s ↦ Z s ω) t j *
                    mgateWeights G x y c h (fun s ↦ Z s ω) t j) Finset.univ).trans_eq ?_
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (hw_nn j)]
          _ ≤ ∑ j : Fin d, (C ^ 2 * h (T : ℝ) ^ 2) *
                mgateWeights G x y c h (fun s ↦ Z s ω) t j :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_right (hloss_bdd t ht ω j) (hw_nn j)
          _ ≤ C ^ 2 * h (T : ℝ) ^ 2 := by
                rw [← Finset.mul_sum]; simpa using mul_le_mul_of_nonneg_left hw_sum hM0
      rw [abs_le]; refine ⟨?_, ?_⟩
      · let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero ‹NeZero d›.out⟩
        have hge : (∑ t ∈ Finset.range T, if a t i₀ then
            ((∑ j : Fin d, mgateLoss G x y c h (fun s ↦ Z s ω) t j *
              mgateWeights G x y c h (fun s ↦ Z s ω) t j) -
              mgateLoss G x y c h (fun s ↦ Z s ω) t i₀) else 0) ≤
            sleepingExpertsRegret a (fun t i ↦ mgateLoss G x y c h (fun s ↦ Z s ω) t i)
              (fun t i ↦ mgateWeights G x y c h (fun s ↦ Z s ω) t i) T := by
          rw [sleepingExpertsRegret_def]
          exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨i₀, rfl⟩
        have hlb : -((T : ℝ) * (2 * (C ^ 2 * h (T : ℝ) ^ 2))) ≤ ∑ t ∈ Finset.range T,
            if a t i₀ then ((∑ j : Fin d, mgateLoss G x y c h (fun s ↦ Z s ω) t j *
              mgateWeights G x y c h (fun s ↦ Z s ω) t j) -
              mgateLoss G x y c h (fun s ↦ Z s ω) t i₀) else 0 := by
          have hsum_c : (T : ℝ) * (2 * (C ^ 2 * h (T : ℝ) ^ 2)) =
              ∑ _t ∈ Finset.range T, (2 * (C ^ 2 * h (T : ℝ) ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [hsum_c, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun t ht ↦ ?_; split_ifs
          · linarith [(abs_le.mp (hdot t (Finset.mem_range.mp ht))).1,
              (abs_le.mp (hloss_bdd t (Finset.mem_range.mp ht) ω i₀)).2]
          · linarith
        linarith
      · rw [sleepingExpertsRegret_le_iff]; intro i
        have hsum_c : (T : ℝ) * (2 * (C ^ 2 * h (T : ℝ) ^ 2)) =
            ∑ _t ∈ Finset.range T, (2 * (C ^ 2 * h (T : ℝ) ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_c]
        refine Finset.sum_le_sum fun t ht ↦ ?_; split_ifs
        · linarith [(abs_le.mp (hdot t (Finset.mem_range.mp ht))).2,
            (abs_le.mp (hloss_bdd t (Finset.mem_range.mp ht) ω i)).1]
        · linarith
  have hconst :
      ∫ _ : Ω, (15 * C ^ 2 * h (T : ℝ) ^ 2 * Real.sqrt ((d : ℝ) * T)) ∂P =
        15 * C ^ 2 * h (T : ℝ) ^ 2 * Real.sqrt ((d : ℝ) * T) := by simp
  exact (integral_mono hse_int (integrable_const _) hpt).trans_eq hconst

/-- MGATE multigroup regret decomposition into the $15 C^2 h(T)^2 \sqrt{d T}$ sleeping-experts
bound plus worst-case per-group conditional Neyman regret. -/
theorem mgate_regret_le_se_add_groupwise {P : Measure Ω} [IsProbabilityMeasure P] [NeZero d]
    {ℱ : Filtration ℕ m0} {G : Fin d → Set 𝒳} {x : ℕ → 𝒳} {y : ℕ → Bool → ℝ}
    {c C : ℝ} (hC : 0 ≤ C) (hy_bdd : ∀ t b, |y t b| ≤ C)
    {h : ℝ → ℝ} (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s) (hh_mono : StrictMonoOn h (Set.Ici 1))
    {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) Z)
    {T : ℕ} (hT : 0 < T) :
    multigroupNeymanRegret P G x y (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) T ≤
      15 * C ^ 2 * h (T : ℝ) ^ 2 * Real.sqrt ((d : ℝ) * T) +
        sSup (Set.range fun i : Fin d ↦
          groupConditionalNeymanRegret P (G i) x y
            (fun t ω ↦ mgateGroupProb G x y c h (fun s ↦ Z s ω) t i) T) := by
  have hZ := hD.treatment_measurable
  have hD' : IsAdaptiveDesign ℱ P (fun t ω ↦ generalMultigroupProb (groupActiveIndicator G x t)
      (mgateWeights G x y c h (fun s ↦ Z s ω) t)
      (mgateGroupProb G x y c h (fun s ↦ Z s ω) t)) Z := by
    simpa only [← mgateDesign_def] using hD
  have hgen := generalMultigroupRegret_le hD' hC hy_bdd
    (H := fun t ↦ h ((t : ℝ) + 1))
    (fun t ↦ le_of_lt (hh_gt2 _ (by linarith [Nat.cast_nonneg (α := ℝ) t])))
    (mgateWeights_stronglyMeasurable G x y c h hZ)
    (fun t ω i ↦ (mgateWeights_prop G x y c h (fun s ↦ Z s ω) t).1 i)
    (fun t ω i hi ↦ (mgateWeights_prop G x y c h (fun s ↦ Z s ω) t).2.1 i hi)
    (fun t ω ha ↦ (mgateWeights_prop G x y c h (fun s ↦ Z s ω) t).2.2 ha)
    (mgateGroupProb_stronglyMeasurable G x y c h hZ)
    (fun t ω i ↦ mgateGroupProb_clipped_at G x y c hh_gt2 hh_mono (fun s ↦ Z s ω) t i
      (by linarith [Nat.cast_nonneg (α := ℝ) t])
      (le_trans (Nat.cast_le.mpr (groupPriorCount_le _ t i)) (by linarith))) T
  dsimp only at hgen
  simp_rw [← mgateDesign_def, ← mgateLoss_def] at hgen
  have hse := mgate_sleepingExperts_regret_le hD hC hy_bdd hh_gt2 hh_mono hT
  linarith

end MgateDesign

end Papers.arxiv_2502_17427
