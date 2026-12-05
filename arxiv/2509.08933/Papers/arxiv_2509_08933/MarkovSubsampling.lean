module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal Rates", arXiv:2509.08933 (v2),
   https://arxiv.org/abs/2509.08933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08933.MarkovAugmentation
public import Papers.arxiv_2509_08933.KnownMoments

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Subsampled Markov Q-Learning and Product-Space Reduction (`arXiv:2509.08933v2`)

Subsampled asynchronous Markovian Q-learning `Robust Async-RAQ-M` (`Algorithm 3`, using
$\widetilde{G}^{\texttt{M}}_t$ from
`\label{eqn:Gt_mod_markovian}`) and the analogous $\tau$-subsampled `Robust Async-Q-M`
extension replacing $\widetilde{G}^{\texttt{M}}_t$ with the moment-aware threshold
$G^{\texttt{M}}_t$, exact trajectory equivalence to asynchronous updates on the
$\tau$-subsampled data stream, and shared product-space coupling reduction via
`Papers.arxiv_2509_08933.measureReal_subsampled_prod_le_iid_prod_add_of_indep`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_08933.subsampledVisitFinset`,
  `Papers.arxiv_2509_08933.subsampledVisitCount`,
  `Papers.arxiv_2509_08933.subsampledVisitIndex`,
  `Papers.arxiv_2509_08933.subsampledRewardBuffer`,
  `Papers.arxiv_2509_08933.subsampledTrimRewardEstimate`,
  `Papers.arxiv_2509_08933.subsampledAsyncQIter`:
  $\tau$-subsampled dynamic reward buffer, trimmed mean estimate, and asynchronous $Q$-updates.
- `Papers.arxiv_2509_08933.subsampledVisitFinset_mul_eq`,
  `Papers.arxiv_2509_08933.subsampledTrimRewardEstimate_mul_eq`,
  `Papers.arxiv_2509_08933.subsampledAsyncQIter_mul_eq_asyncQIter`,
  `Papers.arxiv_2509_08933.asyncQIter_congr_lt`:
  exact trajectory equivalence between $T = n\tau$ Markov subsampled steps and $n$ steps on the
  subsampled stream.
- `Papers.arxiv_2509_08933.prob_subsampled_asyncQ_le_iid_prod_add`:
  shared product-space domination reducing stationary subsampled trajectories to i.i.d. product
  measures.

## Source correspondence

Corresponds to `icml2026_final-v2.tex` (`arXiv:2509.08933v2`):
- Section 4.1 (`\label{sec:Markov samp}`,
  lines 378–395)
- Appendix F (`\label{app:Markov}`, `Algorithm 3` `\label{algo:algo_Markov}` lines 1476–1499,
  `Theorem 8` `\label{thm:coupling}` lines 1540–1547, lines 1473–1620).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

universe u v w

namespace Papers.arxiv_2509_08933

/-! ### 1. Subsampled Markov Algorithms and Trajectory Equivalence -/

section SubsampledMarkovAlgorithms

private lemma trimmedMeanHuber_congr {m n : ℕ} (ε δ : ℝ) {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hmn : m = n) (hxy : ∀ i : Fin m, x i = y ⟨i.1, hmn ▸ i.2⟩) :
    trimmedMeanHuber ε δ x = trimmedMeanHuber ε δ y := by
  subst hmn
  congr 1
  ext i
  exact hxy i

variable {S A : Type*} [DecidableEq S] [DecidableEq A]

/-- Finset of subsampled visit times in `{0, ..., t}` with `j % τ = 0` and `tr j = sa`. -/
def subsampledVisitFinset (τ : ℕ) (tr : ℕ → S × A) (t : ℕ) (sa : S × A) : Finset ℕ :=
  (Finset.range (t + 1)).filter (fun j ↦ j % τ = 0 ∧ tr j = sa)

lemma subsampledVisitFinset_def (τ : ℕ) (tr : ℕ → S × A) (t : ℕ) (sa : S × A) :
    subsampledVisitFinset τ tr t sa =
      (Finset.range (t + 1)).filter (fun j ↦ j % τ = 0 ∧ tr j = sa) := (rfl)

@[simp]
lemma mem_subsampledVisitFinset {τ : ℕ} {tr : ℕ → S × A} {t : ℕ} {sa : S × A} {j : ℕ} :
    j ∈ subsampledVisitFinset τ tr t sa ↔ j ≤ t ∧ j % τ = 0 ∧ tr j = sa := by
  simp [subsampledVisitFinset]

/-- Number of subsampled visits to `(s, a)` up to and including time `t`. -/
def subsampledVisitCount (τ : ℕ) (tr : ℕ → S × A) (t : ℕ) (sa : S × A) : ℕ :=
  (subsampledVisitFinset τ tr t sa).card

lemma subsampledVisitCount_def (τ : ℕ) (tr : ℕ → S × A) (t : ℕ) (sa : S × A) :
    subsampledVisitCount τ tr t sa = (subsampledVisitFinset τ tr t sa).card := (rfl)

/-- Chronological embedding enumerating `subsampledVisitFinset τ tr t sa`. -/
def subsampledVisitIndex (τ : ℕ) (tr : ℕ → S × A) (t : ℕ) (sa : S × A) :
    Fin (subsampledVisitCount τ tr t sa) ↪o ℕ :=
  (subsampledVisitFinset τ tr t sa).orderEmbOfFin rfl

lemma subsampledVisitIndex_def (τ : ℕ) (tr : ℕ → S × A) (t : ℕ) (sa : S × A) :
    subsampledVisitIndex τ tr t sa =
      (subsampledVisitFinset τ tr t sa).orderEmbOfFin (subsampledVisitCount_def τ tr t sa).symm :=
  (rfl)

/-- Chronological subsampled reward buffer at `(s, a)` up to time `t`. -/
def subsampledRewardBuffer (τ : ℕ) (tr : ℕ → S × A) (y : ℕ → ℝ) (t : ℕ) (sa : S × A) :
    Fin (subsampledVisitCount τ tr t sa) → ℝ :=
  fun i ↦ y (subsampledVisitIndex τ tr t sa i)

lemma subsampledRewardBuffer_def (τ : ℕ) (tr : ℕ → S × A) (y : ℕ → ℝ) (t : ℕ) (sa : S × A) :
    subsampledRewardBuffer τ tr y t sa = fun i ↦ y (subsampledVisitIndex τ tr t sa i) := (rfl)

lemma subsampledRewardBuffer_apply (τ : ℕ) (tr : ℕ → S × A) (y : ℕ → ℝ) (t : ℕ) (sa : S × A)
    (i : Fin (subsampledVisitCount τ tr t sa)) :
    subsampledRewardBuffer τ tr y t sa i = y (subsampledVisitIndex τ tr t sa i) := (rfl)

/-- Trimmed-mean reward estimate on the subsampled buffer at `(tr t)`. -/
def subsampledTrimRewardEstimate (τ : ℕ) (tr : ℕ → S × A) (y : ℕ → ℝ) (ε δ₁ : ℝ) (t : ℕ) : ℝ :=
  trimmedMeanHuber ε δ₁ (subsampledRewardBuffer τ tr y t (tr t))

lemma subsampledTrimRewardEstimate_def (τ : ℕ) (tr : ℕ → S × A) (y : ℕ → ℝ) (ε δ₁ : ℝ) (t : ℕ) :
    subsampledTrimRewardEstimate τ tr y ε δ₁ t =
      trimmedMeanHuber ε δ₁ (subsampledRewardBuffer τ tr y t (tr t)) := (rfl)

/-- Subsampled asynchronous Q-learning trajectory (`Algorithm 3`,
`icml2026_final-v2.tex:1476-1499`, formulating `Robust Async-RAQ-M` with
$\widetilde{G}^{\texttt{M}}_t$, and the analogous moment-aware `Robust Async-Q-M` extension with
$G^{\texttt{M}}_t$): updates only when `t % τ = 0` and preserves the Q-table otherwise. -/
def subsampledAsyncQIter [Fintype A] [Nonempty A] (α γ : ℝ) (τ : ℕ)
    (tr : ℕ → S × A) (sNext : ℕ → S) (rTilde : ℕ → ℝ) (Q₀ : S × A → ℝ) : ℕ → S × A → ℝ
  | 0 => Q₀
  | t + 1 =>
      let Q := subsampledAsyncQIter α γ τ tr sNext rTilde Q₀ t
      if t % τ = 0 then asyncQUpdate α γ (tr t) (sNext t) (rTilde t) Q else Q

@[simp]
lemma subsampledAsyncQIter_zero [Fintype A] [Nonempty A] (α γ : ℝ) (τ : ℕ)
    (tr : ℕ → S × A) (sNext : ℕ → S) (rTilde : ℕ → ℝ) (Q₀ : S × A → ℝ) :
    subsampledAsyncQIter α γ τ tr sNext rTilde Q₀ 0 = Q₀ := (rfl)

lemma subsampledAsyncQIter_succ [Fintype A] [Nonempty A] (α γ : ℝ) (τ : ℕ)
    (tr : ℕ → S × A) (sNext : ℕ → S) (rTilde : ℕ → ℝ) (Q₀ : S × A → ℝ) (t : ℕ) :
    subsampledAsyncQIter α γ τ tr sNext rTilde Q₀ (t + 1) =
      if t % τ = 0 then
        asyncQUpdate α γ (tr t) (sNext t) (rTilde t)
          (subsampledAsyncQIter α γ τ tr sNext rTilde Q₀ t)
      else subsampledAsyncQIter α γ τ tr sNext rTilde Q₀ t := (rfl)

/-- At `t = k * τ`, `subsampledVisitFinset` is the `(· * τ)` image of `visitFinset` on the
subsampled trajectory. -/
theorem subsampledVisitFinset_mul_eq {τ : ℕ} (hτ : 0 < τ) (tr : ℕ → S × A) (k : ℕ) (sa : S × A) :
    subsampledVisitFinset τ tr (k * τ) sa =
      (visitFinset (fun m ↦ tr (m * τ)) k sa).map
        ⟨(· * τ), fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hτ h⟩ := by
  ext j
  simp only [mem_subsampledVisitFinset, Finset.mem_map, mem_visitFinset]
  constructor
  · rintro ⟨hj_le, hj_mod, hj_tr⟩
    refine ⟨j / τ, ⟨?_, ?_⟩, ?_⟩
    · exact Nat.le_of_mul_le_mul_right
        ((Nat.div_mul_le_self j τ).trans hj_le) hτ
    · have hmul : (j / τ) * τ = j := by
        have h := Nat.div_add_mod j τ
        rw [hj_mod, add_zero, mul_comm] at h
        exact h
      simpa [hmul] using hj_tr
    · have h := Nat.div_add_mod j τ
      rw [hj_mod, add_zero, mul_comm] at h
      exact h
  · rintro ⟨m, ⟨hm_le, hm_tr⟩, rfl⟩
    exact ⟨Nat.mul_le_mul_right τ hm_le, Nat.mul_mod_left m τ, hm_tr⟩

/-- At `t = k * τ`, `subsampledVisitCount` equals `visitCount` on the subsampled trajectory. -/
lemma subsampledVisitCount_mul_eq {τ : ℕ} (hτ : 0 < τ) (tr : ℕ → S × A) (k : ℕ) (sa : S × A) :
    subsampledVisitCount τ tr (k * τ) sa = visitCount (fun m ↦ tr (m * τ)) k sa := by
  rw [subsampledVisitCount_def, subsampledVisitFinset_mul_eq hτ, Finset.card_map, visitCount_def]

lemma subsampledVisitIndex_mul_eq {τ : ℕ} (hτ : 0 < τ) (tr : ℕ → S × A) (k : ℕ) (sa : S × A)
    (i : Fin (subsampledVisitCount τ tr (k * τ) sa)) :
    subsampledVisitIndex τ tr (k * τ) sa i =
      visitIndex (fun m ↦ tr (m * τ)) k sa
        (Fin.cast (subsampledVisitCount_mul_eq hτ tr k sa) i) * τ := by
  let hvc := subsampledVisitCount_mul_eq hτ tr k sa
  let f : Fin (subsampledVisitCount τ tr (k * τ) sa) → ℕ :=
    fun j ↦ visitIndex (fun m ↦ tr (m * τ)) k sa (Fin.cast hvc j) * τ
  have hf_mem : ∀ j, f j ∈ subsampledVisitFinset τ tr (k * τ) sa := fun j ↦ by
    rw [subsampledVisitFinset_mul_eq hτ, Finset.mem_map]
    exact ⟨visitIndex (fun m ↦ tr (m * τ)) k sa (Fin.cast hvc j),
      visitIndex_mem _ _ _ _, rfl⟩
  have hf_mono : StrictMono f := fun j₁ j₂ hj ↦
    Nat.mul_lt_mul_of_pos_right (visitIndex_strictMono _ _ _ (show Fin.cast hvc j₁ < Fin.cast hvc j₂
      from hj)) hτ
  have heq := Finset.orderEmbOfFin_unique
    (subsampledVisitCount_def τ tr (k * τ) sa).symm hf_mem hf_mono
  rw [subsampledVisitIndex_def]
  exact (congrFun heq i).symm

/-- At `t = k * τ`, `subsampledTrimRewardEstimate` equals `trimRewardEstimate` on the subsampled
stream `(tr (m * τ), y (m * τ))`. -/
theorem subsampledTrimRewardEstimate_mul_eq {τ : ℕ} (hτ : 0 < τ)
    (tr : ℕ → S × A) (y : ℕ → ℝ) (ε δ₁ : ℝ) (k : ℕ) :
    subsampledTrimRewardEstimate τ tr y ε δ₁ (k * τ) =
      trimRewardEstimate (fun m ↦ tr (m * τ)) (fun m ↦ y (m * τ)) ε δ₁ k := by
  rw [subsampledTrimRewardEstimate_def, trimRewardEstimate_def]
  have hvc := subsampledVisitCount_mul_eq hτ tr k (tr (k * τ))
  refine trimmedMeanHuber_congr ε δ₁ hvc fun i ↦ ?_
  rw [subsampledRewardBuffer_apply, rewardBuffer_apply, subsampledVisitIndex_mul_eq hτ]
  rfl

private lemma subsampledAsyncQIter_mul_add_eq [Fintype A] [Nonempty A] (α γ : ℝ)
    {τ : ℕ} (tr : ℕ → S × A) (sNext : ℕ → S) (rTilde : ℕ → ℝ)
    (Q₀ : S × A → ℝ) (m : ℕ) :
    ∀ j ≤ τ,
      subsampledAsyncQIter α γ τ tr sNext rTilde Q₀ (m * τ + j) =
        if j = 0 then subsampledAsyncQIter α γ τ tr sNext rTilde Q₀ (m * τ)
        else asyncQUpdate α γ (tr (m * τ)) (sNext (m * τ)) (rTilde (m * τ))
          (subsampledAsyncQIter α γ τ tr sNext rTilde Q₀ (m * τ)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [← add_assoc, subsampledAsyncQIter_succ, ih (by omega)]
    by_cases hj0 : j = 0
    · subst hj0
      simp [Nat.mul_mod_left]
    · have hj_lt : j < τ := by omega
      have hj_mod : j % τ ≠ 0 := (Nat.mod_eq_of_lt hj_lt).symm ▸ hj0
      simp [hj0, hj_mod]

/-- After `n * τ` iterations, `subsampledAsyncQIter` equals `n` steps of `asyncQIter` on the
subsampled coordinates `(tr (m * τ), sNext (m * τ), rTilde (m * τ))`. -/
theorem subsampledAsyncQIter_mul_eq_asyncQIter [Fintype A] [Nonempty A] (α γ : ℝ)
    {τ : ℕ} (hτ : 0 < τ) (tr : ℕ → S × A) (sNext : ℕ → S) (rTilde : ℕ → ℝ)
    (Q₀ : S × A → ℝ) (n : ℕ) :
    subsampledAsyncQIter α γ τ tr sNext rTilde Q₀ (n * τ) =
      asyncQIter α γ (fun m ↦ tr (m * τ)) (fun m ↦ sNext (m * τ))
        (fun m ↦ rTilde (m * τ)) Q₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, subsampledAsyncQIter_mul_add_eq α γ tr sNext rTilde Q₀ n τ le_rfl]
    simp [hτ.ne', ih, asyncQIter_succ]

/-- For every horizon `t`, `subsampledAsyncQIter` with threshold `j ↦ G ((j / τ) * τ)` equals
that with threshold `G` directly, since updates occur only when `j % τ = 0`. -/
theorem subsampledAsyncQIter_thresholdedReward_div_mul [Fintype A] [Nonempty A]
    (α γ : ℝ) (τ : ℕ) (tr : ℕ → S × A) (sNext : ℕ → S)
    (G rBar : ℕ → ℝ) (Q₀ : S × A → ℝ) (t : ℕ) :
    subsampledAsyncQIter α γ τ tr sNext
      (fun m ↦ thresholdedReward (fun j ↦ G ((j / τ) * τ)) rBar m) Q₀ t =
    subsampledAsyncQIter α γ τ tr sNext
      (fun m ↦ thresholdedReward G rBar m) Q₀ t := by
  induction t with
  | zero => simp only [subsampledAsyncQIter_zero]
  | succ t ih =>
    simp only [subsampledAsyncQIter_succ, ih]
    split_ifs with ht
    · rw [thresholdedReward_def, thresholdedReward_def,
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ht)]
    · rfl

lemma trimRewardEstimate_congr_le {tr₁ tr₂ : ℕ → S × A} {y₁ y₂ : ℕ → ℝ} (ε δ₁ : ℝ) (j : ℕ)
    (htr : ∀ m ≤ j, tr₁ m = tr₂ m) (hy : ∀ m ≤ j, y₁ m = y₂ m) :
    trimRewardEstimate tr₁ y₁ ε δ₁ j = trimRewardEstimate tr₂ y₂ ε δ₁ j := by
  have htrj : tr₁ j = tr₂ j := htr j le_rfl
  have hfs : visitFinset tr₁ j (tr₁ j) = visitFinset tr₂ j (tr₂ j) := by
    ext m
    simp only [mem_visitFinset]
    exact ⟨fun ⟨hm, h⟩ ↦ ⟨hm, by rw [← htr m hm, h, htrj]⟩,
      fun ⟨hm, h⟩ ↦ ⟨hm, by rw [htr m hm, h, htrj]⟩⟩
  have hvc : visitCount tr₁ j (tr₁ j) = visitCount tr₂ j (tr₂ j) := by
    rw [visitCount_def, visitCount_def, hfs]
  rw [trimRewardEstimate_def, trimRewardEstimate_def]
  refine trimmedMeanHuber_congr ε δ₁ hvc fun i ↦ ?_
  rw [rewardBuffer_apply, rewardBuffer_apply]
  have hidx_mem := visitIndex_mem tr₁ j (tr₁ j) i
  have hidx_le : visitIndex tr₁ j (tr₁ j) i ≤ j := (mem_visitFinset.mp hidx_mem).1
  have hidx_eq : visitIndex tr₁ j (tr₁ j) i =
      visitIndex tr₂ j (tr₂ j) ⟨i.1, hvc ▸ i.isLt⟩ := by
    let g : Fin (visitCount tr₁ j (tr₁ j)) → ℕ :=
      fun a ↦ visitIndex tr₂ j (tr₂ j) ⟨a.1, hvc ▸ a.isLt⟩
    have hg_mem : ∀ a, g a ∈ visitFinset tr₁ j (tr₁ j) := fun a ↦ by
      rw [hfs]; exact visitIndex_mem _ _ _ _
    have hg_mono : StrictMono g := fun a₁ a₂ ha ↦
      visitIndex_strictMono _ _ _ (Fin.mk_lt_mk.mpr ha)
    have heq := Finset.orderEmbOfFin_unique (visitCount_def tr₁ j (tr₁ j)).symm hg_mem hg_mono
    rw [visitIndex_def tr₁ j (tr₁ j)]
    exact (congrFun heq i).symm
  rw [← hidx_eq]
  exact hy _ hidx_le

/-- Agreement of `asyncQIter` up to horizon `n` whenever `(tr, sNext, rTilde)` agree on `< n`
and initial tables agree. -/
theorem asyncQIter_congr_lt [Fintype A] [Nonempty A] (α γ : ℝ)
    {tr₁ tr₂ : ℕ → S × A} {sNext₁ sNext₂ : ℕ → S} {rTilde₁ rTilde₂ : ℕ → ℝ}
    {Q₀₁ Q₀₂ : S × A → ℝ} {n : ℕ}
    (hQ₀ : Q₀₁ = Q₀₂)
    (htr : ∀ m < n, tr₁ m = tr₂ m)
    (hsNext : ∀ m < n, sNext₁ m = sNext₂ m)
    (hr : ∀ m < n, rTilde₁ m = rTilde₂ m) :
    ∀ t ≤ n, asyncQIter α γ tr₁ sNext₁ rTilde₁ Q₀₁ t =
      asyncQIter α γ tr₂ sNext₂ rTilde₂ Q₀₂ t := by
  intro t
  induction t with
  | zero => intro _; simpa only [asyncQIter_zero] using hQ₀
  | succ t ih =>
    intro ht
    have htn : t < n := Nat.lt_of_succ_le ht
    rw [asyncQIter_succ, asyncQIter_succ, ih htn.le, htr t htn, hsNext t htn, hr t htn]

end SubsampledMarkovAlgorithms

/-! ### 2. Shared Product-Space Reduction (`Theorem 6`, `Theorem 8`) -/

section ProductSpaceReduction

private def qNorm {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (q : S × A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun sa ↦ |q sa|)

private lemma qNorm_eq_norm {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (q : S × A → ℝ) : qNorm q = ‖q‖ := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦ ?_
    simpa [Real.norm_eq_abs] using norm_le_pi_norm q sa
  · obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    have h0 : 0 ≤ qNorm q := (abs_nonneg _).trans
      (Finset.le_sup' (fun x ↦ |q x|) (Finset.mem_univ (s₀, a₀)))
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun sa ↦ ?_
    dsimp only [qNorm]
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun x ↦ |q x|) (Finset.mem_univ sa)

private lemma measurable_qNorm {Ω S A : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] {f : Ω → S × A → ℝ} (hf : Measurable f) :
    Measurable (fun ω ↦ qNorm (f ω)) := by
  have hpt (sa : S × A) : Measurable (fun ω ↦ |f ω sa|) :=
    continuous_abs.measurable.comp ((measurable_pi_apply sa).comp hf)
  have hsup (U : Finset (S × A)) (hU : U.Nonempty) :
      Measurable (fun ω ↦ U.sup' hU (fun sa ↦ |f ω sa|)) := by
    induction hU using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hpt a
    | cons a U ha hU ih =>
      have heq : (fun ω ↦ (Finset.cons a U ha).sup' (Finset.cons_nonempty ha)
          (fun b ↦ |f ω b|)) = fun ω ↦ max |f ω a| (U.sup' hU (fun b ↦ |f ω b|)) := by
        ext ω; exact Finset.sup'_cons (f := fun b ↦ |f ω b|) (H := hU)
      rw [heq]; exact (hpt a).max ih
  exact hsup Finset.univ Finset.univ_nonempty

private lemma measurable_uncurry_of_finite {X Θ : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Θ]
    (g : X → Θ → ℝ) (hg : ∀ x, Measurable (g x)) :
    Measurable (fun p : X × Θ ↦ g p.1 p.2) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have heq : (fun p : X × Θ ↦ g p.1 p.2) =
      fun p ↦ ∑ x : X, if p.1 = x then g x p.2 else 0 := by
    ext ⟨x₀, θ⟩
    simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun x _ ↦
    Measurable.ite (measurable_fst (measurableSet_singleton x))
      ((hg x).comp measurable_snd) measurable_const

private lemma identDistrib_snd_comp_U {Ω Ω₁ Θ β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Θ] [MeasurableSpace β]
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P₁' : Measure Ω₁} [IsProbabilityMeasure P₁']
    {U : Ω → Θ} (hU : Measurable U) {f : Θ → β} (hf : Measurable f) :
    IdentDistrib (fun ω' : Ω₁ × Θ ↦ f ω'.2) (fun ω ↦ f (U ω))
      (P₁'.prod (Pmeas.map U)) Pmeas :=
  have : IsProbabilityMeasure (Pmeas.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr ‹_›
  ⟨(hf.comp measurable_snd).aemeasurable, (hf.comp hU).aemeasurable, by
    change (P₁'.prod (Pmeas.map U)).map (f ∘ Prod.snd) = Pmeas.map (f ∘ U)
    rw [← Measure.map_map hf measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_map hf hU]⟩

private lemma iIndepFun_snd_comp_U {Ω Ω₁ Θ β : Type*} {n : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Θ] [MeasurableSpace β]
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P₁' : Measure Ω₁} [IsProbabilityMeasure P₁']
    {U : Ω → Θ} (hU : Measurable U) {f : Fin n → Θ → β} (hf : ∀ k, Measurable (f k))
    (hind : iIndepFun (fun k ω ↦ f k (U ω)) Pmeas) :
    iIndepFun (fun k (ω' : Ω₁ × Θ) ↦ f k ω'.2) (P₁'.prod (Pmeas.map U)) := by
  have : IsProbabilityMeasure (Pmeas.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr ‹_›
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
    ((hf k).comp hU).aemeasurable).mp hind
  refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
    ((hf k).comp measurable_snd).aemeasurable).mpr ?_
  have hf_all : Measurable (fun θ (k : Fin n) ↦ f k θ) := measurable_pi_iff.2 hf
  change (P₁'.prod (Pmeas.map U)).map ((fun θ (k : Fin n) ↦ f k θ) ∘ Prod.snd) =
    Measure.pi fun k ↦ (P₁'.prod (Pmeas.map U)).map (fun ω' ↦ f k ω'.2)
  rw [← Measure.map_map hf_all measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_map hf_all hU,
    show ((fun θ (k : Fin n) ↦ f k θ) ∘ U) = fun ω k ↦ (f k ∘ U) ω from rfl, hpi]
  congr 1
  funext k
  exact (identDistrib_snd_comp_U hU (hf k)).map_eq.symm

private lemma indepFun_eval_fst_prod_prefix_snd_lift
    {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂] {n : ℕ}
    {μ₁ : Measure S₁} {μ₂ : Measure S₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (k : Fin n) :
    let P₁ : Measure (Fin n → S₁) := Measure.pi (fun _ : Fin n ↦ μ₁)
    IndepFun (fun ω : (Fin n → S₁) × S₂ ↦ ω.1 k)
      (fun ω : (Fin n → S₁) × S₂ ↦ (fun i : {i : Fin n // i.1 < k.1} ↦ ω.1 i.1, ω.2))
      (P₁.prod μ₂) := by
  intro P₁
  have hind₁ := ((iIndepFun_pi (μ := fun _ : Fin n ↦ μ₁)
      (fun _ ↦ measurable_id.aemeasurable)).indepFun_set {k} {i : Fin n | i.1 < k.1}
      (Set.disjoint_singleton_left.mpr (by simp)) (fun i ↦ measurable_pi_apply i)).comp
    (show Measurable (fun z : ∀ _ : ({k} : Set (Fin n)), S₁ ↦ z ⟨k, Set.mem_singleton k⟩)
      from measurable_pi_apply _) measurable_id
  let U : (Fin n → S₁) × S₂ → S₁ := fun ω ↦ ω.1 k
  let V : (Fin n → S₁) × S₂ → ({i : Fin n // i.1 < k.1} → S₁) × S₂ :=
    fun ω ↦ (fun i ↦ ω.1 i.1, ω.2)
  have hU : Measurable U := (measurable_pi_apply k).comp measurable_fst
  have hV : Measurable V := ((measurable_pi_iff.2 fun (i : {i : Fin n // i.1 < k.1}) ↦
    measurable_pi_apply i.1).comp measurable_fst).prodMk measurable_snd
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  rw [show (P₁.prod μ₂) (U ⁻¹' A ∩ V ⁻¹' B) =
      P₁ ((fun ω₁ ↦ ω₁ k) ⁻¹' A) * (P₁.prod μ₂) (V ⁻¹' B) by
    rw [Measure.prod_apply_symm ((hU hA).inter (hV hB)), Measure.prod_apply_symm (hV hB),
      show (fun ω₂ ↦ P₁ ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (U ⁻¹' A ∩ V ⁻¹' B))) =
          fun ω₂ ↦ P₁ ((fun ω₁ ↦ ω₁ k) ⁻¹' A) * P₁ ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (V ⁻¹' B)) from
        funext fun ω₂ ↦ (indepFun_iff_measure_inter_preimage_eq_mul.mp hind₁) A
          ((fun r : {i : Fin n // i.1 < k.1} → S₁ ↦ (r, ω₂)) ⁻¹' B) hA
          (measurable_prodMk_right hB)]
    exact lintegral_const_mul _ (measurable_measure_prodMk_right (hV hB)),
    show U ⁻¹' A = ((fun ω₁ ↦ ω₁ k) ⁻¹' A) ×ˢ Set.univ from by ext ⟨ω₁, ω₂⟩; simp [U],
    Measure.prod_prod, measure_univ, mul_one]

/-- Product-space coupling reduction (`Section 4.1` `\label{sec:Markov samp}`, `Theorem 6`
`\label{thm:Mkv}`, `icml2026_final-v2.tex:378-395`; `Appendix F`
`\label{app:Markov}`, `Algorithm 3` `\label{algo:algo_Markov}`, `Theorem 8`
`\label{thm:coupling}`, `icml2026_final-v2.tex:1473-1620`): bounds the failure probability of
a $\tau$-subsampled asynchronous $Q$-learning run under the stationary Markov chain by an i.i.d.
product-space failure bound plus the mixing coupling error. -/
theorem prob_subsampled_asyncQ_le_iid_prod_add
    {S : Type u} {A : Type v} {Ω : Type w}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hAp : (behaviorStateMatrix P μ).IsAperiodic)
    {R : S → A → ℝ} {σBar : ℝ} {γ α ε δ δ₁ B₀ c₀ c_tail : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB₀ : 0 ≤ B₀)
    {T n : ℕ} (hn : 0 < n) (hT_ge : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_eq : T = n * augBlockLen P μ hIrr T δ)
    (G : ℕ → ℝ) (Z : ℕ → Ω → AugState P μ)
    (hZ : HasLaw (fun ω t ↦ Z t ω)
      (TauCeti.Probability.markovChainLaw (augStationaryMeasure P μ hIrr)
        (augTransitionKernel P μ)) Pmeas)
    {y advR advSeed : ℕ → Ω → ℝ} {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool}
    {Q₀ : Ω → S × A → ℝ}
    (advFn : ∀ k : Fin n, ({i : Fin n // i.1 ≤ k.1} → AugState P μ) →
      ((Fin n → (S × A → ℝ) × Bool × ℝ) × (S × A → ℝ)) → ℝ)
    (hadvFn : ∀ k : Fin n, ∀ pfx : ({i : Fin n // i.1 ≤ k.1} → AugState P μ),
      Measurable (advFn k pfx))
    (hQ₀_meas : Measurable Q₀) (hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ B₀)
    (hclean_meas : ∀ k < n, ∀ sa : S × A,
      Measurable (cleanR (k * augBlockLen P μ hIrr T δ) sa))
    (hIndep_clean : ∀ sa : S × A,
      iIndepFun (fun k : Fin n ↦ cleanR (k.1 * augBlockLen P μ hIrr T δ) sa) Pmeas)
    (hident : ∀ k < n, ∀ sa : S × A,
      IdentDistrib (cleanR (k * augBlockLen P μ hIrr T δ) sa) (cleanR 0 sa) Pmeas Pmeas)
    (hL2 : ∀ k < n, ∀ sa : S × A,
      MemLp (cleanR (k * augBlockLen P μ hIrr T δ) sa) 2 Pmeas)
    (hmean : ∀ k < n, ∀ sa : S × A,
      ∫ ω, cleanR (k * augBlockLen P μ hIrr T δ) sa ω ∂Pmeas = R sa.1 sa.2)
    (hvar : ∀ k < n, ∀ sa : S × A,
      ∫ ω, (cleanR (k * augBlockLen P μ hIrr T δ) sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ σBar ^ 2)
    (hcorr_meas : ∀ k < n, Measurable (corr (k * augBlockLen P μ hIrr T δ)))
    (hIndep_corr :
      iIndepFun (fun k : Fin n ↦ corr (k.1 * augBlockLen P μ hIrr T δ)) Pmeas)
    (hcorr_prob : ∀ k < n,
      Pmeas.real {ω | corr (k * augBlockLen P μ hIrr T δ) ω = true} = ε)
    (hadvSeed_meas : ∀ k < n, Measurable (advSeed (k * augBlockLen P μ hIrr T δ)))
    (hy_eq : ∀ k < n, ∀ ω,
      y (k * augBlockLen P μ hIrr T δ) ω =
        if corr (k * augBlockLen P μ hIrr T δ) ω then
          advR (k * augBlockLen P μ hIrr T δ) ω
        else cleanR (k * augBlockLen P μ hIrr T δ)
          ((Z (k * augBlockLen P μ hIrr T δ) ω).val.1,
            (Z (k * augBlockLen P μ hIrr T δ) ω).val.2.1) ω)
    (hadvR : ∀ k : Fin n, ∀ ω, advR (k.1 * augBlockLen P μ hIrr T δ) ω =
      advFn k (fun i ↦ Z (i.1.1 * augBlockLen P μ hIrr T δ) ω)
        (fun i : Fin n ↦ (fun sa ↦ cleanR (i.1 * augBlockLen P μ hIrr T δ) sa ω,
          corr (i.1 * augBlockLen P μ hIrr T δ) ω,
          advSeed (i.1 * augBlockLen P μ hIrr T δ) ω), Q₀ ω))
    (hIndep_sub_U : IndepFun
      (fun ω ↦ subsampledPath (augBlockLen P μ hIrr T δ) n (fun t ↦ Z t ω))
      (fun ω ↦ (fun i : Fin n ↦ (fun sa ↦ cleanR (i.1 * augBlockLen P μ hIrr T δ) sa ω,
        corr (i.1 * augBlockLen P μ hIrr T δ) ω,
        advSeed (i.1 * augBlockLen P μ hIrr T δ) ω), Q₀ ω)) Pmeas)
    {δ' : ℝ}
    (hIID : ∀ {Ω' : Type (max u v)} {mΩ' : MeasurableSpace Ω'}
      {P' : Measure Ω'} [IsProbabilityMeasure P'] {ℱ' : Filtration ℕ mΩ'}
      {tr' : ℕ → Ω' → S × A} {sNext' : ℕ → Ω' → S} {y' advR' : ℕ → Ω' → ℝ}
      {cleanR' : ℕ → S × A → Ω' → ℝ} {corr' : ℕ → Ω' → Bool} {Q₀' : Ω' → S × A → ℝ},
      Measurable[ℱ' 0] Q₀' →
      (∀ ω', ‖Q₀' ω'‖ ≤ B₀) →
      (∀ k < n, Measurable[ℱ' (k + 1)] (tr' k)) →
      (∀ k < n, Measurable[ℱ' (k + 1)] (sNext' k)) →
      (∀ k < n, Measurable[ℱ' (k + 1)] (y' k)) →
      (∀ k < n, Indep (MeasurableSpace.comap (fun ω' ↦ (tr' k ω', sNext' k ω')) inferInstance)
        (ℱ' k) P') →
      (∀ k < n, ∀ sa : S × A, ∀ s' : S,
        P'.real {ω' | tr' k ω' = sa ∧ sNext' k ω' = s'} =
          stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal) →
      (∀ k < n, ∀ ω', y' k ω' = if corr' k ω' then advR' k ω' else cleanR' k (tr' k ω') ω') →
      (∀ sa : S × A, iIndepFun (fun k : Fin n ↦ cleanR' k.1 sa) P') →
      (∀ k < n, ∀ sa : S × A, IdentDistrib (cleanR' k sa) (cleanR' 0 sa) P' P') →
      (∀ k < n, ∀ sa : S × A, MemLp (cleanR' k sa) 2 P') →
      (∀ k < n, ∀ sa : S × A, ∫ ω', cleanR' k sa ω' ∂P' = R sa.1 sa.2) →
      (∀ k < n, ∀ sa : S × A, ∫ ω', (cleanR' k sa ω' - R sa.1 sa.2) ^ 2 ∂P' ≤ σBar ^ 2) →
      (∀ k < n, Measurable (corr' k)) →
      iIndepFun (fun k : Fin n ↦ corr' k.1) P' →
      (∀ k < n, P'.real {ω' | corr' k ω' = true} = ε) →
      (∀ sa : S × A, IndepFun (fun ω' (k : Fin n) ↦ tr' k.1 ω')
        (fun ω' (k : Fin n) ↦ (cleanR' k.1 sa ω', corr' k.1 ω')) P') →
      P'.real {ω' | ¬ (‖asyncQIter α γ (fun m ↦ tr' m ω') (fun m ↦ sNext' m ω')
        (fun m ↦ thresholdedReward G
          (fun j ↦ trimRewardEstimate (fun m ↦ tr' m ω') (fun m ↦ y' m ω') ε δ₁ j) m)
        (Q₀' ω') n - optQValue P R hγ₀ hγ₁‖ ≤
          c₀ * ‖Q₀' ω' - optQValue P R hγ₀ hγ₁‖ + c_tail)} ≤ δ') :
    let τ := augBlockLen P μ hIrr T δ
    let tr : ℕ → Ω → S × A := fun t ω ↦ ((Z t ω).val.1, (Z t ω).val.2.1)
    let sNext : ℕ → Ω → S := fun t ω ↦ (Z t ω).val.2.2
    let Q := fun k ω ↦ subsampledAsyncQIter α γ τ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (fun m ↦ thresholdedReward (fun j ↦ G (j / τ))
        (subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁) m)
      (Q₀ ω) k
    let Qstar := optQValue P R hγ₀ hγ₁
    Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ c₀ * ‖Q₀ ω - Qstar‖ + c_tail)} ≤
      δ' + if augMixingTime P μ hIrr = 0 then 0 else δ / 2 := by
  classical
  intro τ tr sNext Q Qstar
  let Θ := (Fin n → (S × A → ℝ) × Bool × ℝ) × (S × A → ℝ)
  let U : Ω → Θ := fun ω ↦
    (fun i : Fin n ↦ (fun sa ↦ cleanR (i.1 * τ) sa ω, corr (i.1 * τ) ω,
      advSeed (i.1 * τ) ω), Q₀ ω)
  have hU_meas : Measurable U :=
    (measurable_pi_iff.2 fun (i : Fin n) ↦
      (measurable_pi_iff.2 fun sa ↦ hclean_meas i.1 i.isLt sa).prodMk
        ((hcorr_meas i.1 i.isLt).prodMk (hadvSeed_meas i.1 i.isLt))).prodMk hQ₀_meas
  let Ω' := (Fin n → AugState P μ) × Θ
  let P₁' : Measure (Fin n → AugState P μ) :=
    Measure.pi fun _ : Fin n ↦ augStationaryMeasure P μ hIrr
  have : IsProbabilityMeasure P₁' := by dsimp only [P₁']; infer_instance
  let P' : Measure Ω' := P₁'.prod (Pmeas.map U)
  have : IsProbabilityMeasure (Pmeas.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_meas.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure P' := by dsimp only [P']; infer_instance
  let obs' (m : ℕ) (ω' : Ω') : ({i : Fin n // i.1 < m} → AugState P μ) × Θ :=
    (fun i ↦ ω'.1 i.1, ω'.2)
  have hobs'_meas (m : ℕ) : Measurable (obs' m) :=
    ((measurable_pi_iff.2 fun (i : {i : Fin n // i.1 < m}) ↦ measurable_pi_apply i.1).comp
      measurable_fst).prodMk measurable_snd
  let ℱ' : Filtration ℕ (inferInstance : MeasurableSpace Ω') :=
    { seq := fun m ↦ MeasurableSpace.comap (obs' m) inferInstance
      mono' := fun m₁ m₂ hm ↦ by
        let φ : ({i : Fin n // i.1 < m₂} → AugState P μ) × Θ →
            ({i : Fin n // i.1 < m₁} → AugState P μ) × Θ :=
          fun q ↦ (fun i ↦ q.1 ⟨i.1, lt_of_lt_of_le i.2 hm⟩, q.2)
        have hφ : Measurable φ := ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).comp
          measurable_fst).prodMk measurable_snd
        change MeasurableSpace.comap (φ ∘ obs' m₂) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hφ.comap_le
      le' := fun m ↦ (hobs'_meas m).comap_le }
  have hobs'_F (m : ℕ) : Measurable[ℱ' m] (obs' m) := Measurable.of_comap_le (m₁ := ℱ' m) le_rfl
  let Q₀' : Ω' → S × A → ℝ := fun ω' ↦ if qNorm ω'.2.2 ≤ B₀ then ω'.2.2 else 0
  let saDef : S × A := (Classical.arbitrary S, Classical.arbitrary A)
  let tr' : ℕ → Ω' → S × A := fun k ω' ↦
    if hk : k < n then ((ω'.1 ⟨k, hk⟩).val.1, (ω'.1 ⟨k, hk⟩).val.2.1) else saDef
  let sNext' : ℕ → Ω' → S := fun k ω' ↦
    if hk : k < n then (ω'.1 ⟨k, hk⟩).val.2.2 else Classical.arbitrary S
  let cleanR' : ℕ → S × A → Ω' → ℝ := fun k sa ω' ↦
    if hk : k < n then (ω'.2.1 ⟨k, hk⟩).1 sa else 0
  let corr' : ℕ → Ω' → Bool := fun k ω' ↦
    if hk : k < n then (ω'.2.1 ⟨k, hk⟩).2.1 else false
  let advR' : ℕ → Ω' → ℝ := fun k ω' ↦
    if hk : k < n then advFn ⟨k, hk⟩ (fun i ↦ ω'.1 i.1) ω'.2 else 0
  let y' : ℕ → Ω' → ℝ := fun k ω' ↦ if corr' k ω' then advR' k ω' else cleanR' k (tr' k ω') ω'
  have hθ'_F (m : ℕ) : Measurable[ℱ' m] (fun ω' : Ω' ↦ ω'.2) :=
    (measurable_snd (α := {i : Fin n // i.1 < m} → AugState P μ)).comp (hobs'_F m)
  have hQ₀'_meas : Measurable[ℱ' 0] Q₀' := by
    have hθ2' : Measurable[ℱ' 0] (fun ω' : Ω' ↦ ω'.2.2) :=
      (measurable_snd (α := Fin n → (S × A → ℝ) × Bool × ℝ)).comp (hθ'_F 0)
    have hqClip : Measurable (fun q : S × A → ℝ ↦ if qNorm q ≤ B₀ then q else 0) :=
      Measurable.ite ((measurable_qNorm measurable_id) measurableSet_Iic) measurable_id
        measurable_const
    exact hqClip.comp hθ2'
  have hQ₀'_bd : ∀ ω', ‖Q₀' ω'‖ ≤ B₀ := fun ω' ↦ by
    dsimp only [Q₀']
    split_ifs with h
    · exact (qNorm_eq_norm ω'.2.2).symm ▸ h
    · simpa using hB₀
  have hω1'_F (k : ℕ) (hk : k < n) : Measurable[ℱ' (k + 1)] (fun ω' : Ω' ↦ ω'.1 ⟨k, hk⟩) :=
    (measurable_pi_apply (⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ : {i : Fin n // i.1 < k + 1})).comp
      ((measurable_fst (β := Θ)).comp (hobs'_F (k + 1)))
  have htr'_F : ∀ k < n, Measurable[ℱ' (k + 1)] (tr' k) := fun k hk ↦
    (show tr' k = fun ω' ↦ ((ω'.1 ⟨k, hk⟩).val.1, (ω'.1 ⟨k, hk⟩).val.2.1) from
      funext fun ω' ↦ by simp [tr', hk]) ▸ augState_sa_measurable.comp (hω1'_F k hk)
  have hsNext'_F : ∀ k < n, Measurable[ℱ' (k + 1)] (sNext' k) := fun k hk ↦
    (show sNext' k = fun ω' ↦ (ω'.1 ⟨k, hk⟩).val.2.2 from
      funext fun ω' ↦ by simp [sNext', hk]) ▸
      augState_next_measurable.comp (hω1'_F k hk)
  have hcorr'_F (k : ℕ) (hk : k < n) : Measurable[ℱ' (k + 1)] (corr' k) := by
    have hproj : Measurable (fun θ : Θ ↦ (θ.1 ⟨k, hk⟩).2.1) :=
      measurable_fst.comp (measurable_snd.comp
        ((measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_fst))
    exact (show corr' k = (fun θ : Θ ↦ (θ.1 ⟨k, hk⟩).2.1) ∘ (fun ω' : Ω' ↦ ω'.2) from
      funext fun ω' ↦ by simp [corr', hk]) ▸ hproj.comp (hθ'_F (k + 1))
  have hadvR'_F (k : ℕ) (hk : k < n) : Measurable[ℱ' (k + 1)] (advR' k) := by
    let pfxMap : ({i : Fin n // i.1 < k + 1} → AugState P μ) × Θ →
        ({i : Fin n // i.1 ≤ k} → AugState P μ) × Θ :=
      fun p ↦ (fun i ↦ p.1 ⟨i.1, Nat.lt_succ_of_le i.2⟩, p.2)
    have hpfx_meas : Measurable pfxMap :=
      ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).comp measurable_fst).prodMk
        measurable_snd
    have hadv_joint : Measurable
        (fun p : ({i : Fin n // i.1 ≤ k} → AugState P μ) × Θ ↦ advFn ⟨k, hk⟩ p.1 p.2) :=
      measurable_uncurry_of_finite (advFn ⟨k, hk⟩) (hadvFn ⟨k, hk⟩)
    rw [show advR' k = (fun p ↦ advFn ⟨k, hk⟩ p.1 p.2) ∘ pfxMap ∘ obs' (k + 1) from
      funext fun ω' ↦ by simp [advR', hk, pfxMap, obs']]
    exact (hadv_joint.comp hpfx_meas).comp (hobs'_F (k + 1))
  have hclean'_F (k : ℕ) (hk : k < n) :
      Measurable[ℱ' (k + 1)] (fun ω' ↦ cleanR' k (tr' k ω') ω') := by
    let f : (S × A) × Θ → ℝ := fun p ↦ (p.2.1 ⟨k, hk⟩).1 p.1
    have hf : Measurable f := measurable_uncurry_of_finite (fun sa (θ : Θ) ↦ (θ.1 ⟨k, hk⟩).1 sa)
      fun sa ↦ (measurable_pi_apply sa).comp (measurable_fst.comp
        ((measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_fst))
    rw [show (fun ω' ↦ cleanR' k (tr' k ω') ω') = fun ω' ↦ f (tr' k ω', ω'.2) from
      funext fun ω' ↦ by simp [cleanR', hk, f]]
    exact hf.comp ((htr'_F k hk).prodMk (hθ'_F (k + 1)))
  have hy'_F : ∀ k < n, Measurable[ℱ' (k + 1)] (y' k) := fun k hk ↦
    Measurable.ite ((hcorr'_F k hk) (measurableSet_singleton true)) (hadvR'_F k hk)
      (hclean'_F k hk)
  have hIndep'_step : ∀ k < n,
      Indep (MeasurableSpace.comap (fun ω' ↦ (tr' k ω', sNext' k ω')) inferInstance)
        (ℱ' k) P' := fun k hk ↦ by
    let mapZ : AugState P μ → (S × A) × S := fun z ↦ ((z.val.1, z.val.2.1), z.val.2.2)
    have hmapZ : Measurable mapZ := augState_sa_measurable.prodMk augState_next_measurable
    have hind := (indepFun_eval_fst_prod_prefix_snd_lift (μ₁ := augStationaryMeasure P μ hIrr)
      (μ₂ := Pmeas.map U) ⟨k, hk⟩).comp hmapZ measurable_id
    rw [show (fun ω' : Ω' ↦ (tr' k ω', sNext' k ω')) = fun ω' ↦ mapZ (ω'.1 ⟨k, hk⟩) from
      funext fun ω' ↦ by simp [tr', sNext', hk, mapZ]]
    exact hind
  have hmp_eval (k : ℕ) (hk : k < n) :
      MeasurePreserving (fun ω' : Ω' ↦ ω'.1 ⟨k, hk⟩) P' (augStationaryMeasure P μ hIrr) :=
    (measurePreserving_eval (fun _ : Fin n ↦ augStationaryMeasure P μ hIrr) ⟨k, hk⟩).comp
      measurePreserving_fst
  have hlaw'_step : ∀ k < n, ∀ sa : S × A, ∀ s' : S,
      P'.real {ω' | tr' k ω' = sa ∧ sNext' k ω' = s'} =
        stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal := fun k hk sa s' ↦ by
    let Eset : Set (AugState P μ) := {z | (z.val.1, z.val.2.1) = sa ∧ z.val.2.2 = s'}
    have hEset_meas : MeasurableSet Eset :=
      (augState_sa_measurable (measurableSet_singleton sa)).inter
        (augState_next_measurable (measurableSet_singleton s'))
    rw [show {ω' : Ω' | tr' k ω' = sa ∧ sNext' k ω' = s'} =
        (fun ω' : Ω' ↦ ω'.1 ⟨k, hk⟩) ⁻¹' Eset from by ext ω'; simp [tr', sNext', hk, Eset],
      measureReal_def, (hmp_eval k hk).measure_preimage hEset_meas.nullMeasurableSet,
      ← measureReal_def, augStationaryMeasure_real_step]
  let projClean (sa : S × A) (k : Fin n) (θ : Θ) : ℝ := (θ.1 k).1 sa
  have hprojClean (sa : S × A) (k : Fin n) : Measurable (projClean sa k) :=
    (measurable_pi_apply sa).comp
      (measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst))
  have hIndep'_clean : ∀ sa : S × A, iIndepFun (fun k : Fin n ↦ cleanR' k.1 sa) P' := fun sa ↦ by
    have h := iIndepFun_snd_comp_U (P₁' := P₁') hU_meas (hprojClean sa) (hIndep_clean sa)
    exact (show (fun k : Fin n ↦ cleanR' k.1 sa) = fun k ω' ↦ projClean sa k ω'.2 from by
      ext k ω'; simp [cleanR', k.isLt, projClean]) ▸ h
  have hident_clean (k : ℕ) (hk : k < n) (sa : S × A) :
      IdentDistrib (cleanR' k sa) (cleanR (k * τ) sa) P' Pmeas := by
    have h := identDistrib_snd_comp_U (Pmeas := Pmeas) (P₁' := P₁') hU_meas
      (hprojClean sa ⟨k, hk⟩)
    exact (show cleanR' k sa = fun ω' : Ω' ↦ projClean sa ⟨k, hk⟩ ω'.2 from by
      ext ω'; simp [cleanR', hk, projClean]) ▸
      (show cleanR (k * τ) sa = fun ω ↦ projClean sa ⟨k, hk⟩ (U ω) from by
        ext ω; simp [projClean, U]) ▸ h
  have hident'_clean : ∀ k < n, ∀ sa : S × A,
      IdentDistrib (cleanR' k sa) (cleanR' 0 sa) P' P' := fun k hk sa ↦
    (hident_clean k hk sa).trans ((hident k hk sa).trans (by
      simpa only [Nat.zero_mul] using (hident_clean 0 hn sa).symm))
  have hL2' : ∀ k < n, ∀ sa : S × A, MemLp (cleanR' k sa) 2 P' := fun k hk sa ↦
    (hident_clean k hk sa).symm.memLp_snd (hL2 k hk sa)
  have hmean' : ∀ k < n, ∀ sa : S × A, ∫ ω', cleanR' k sa ω' ∂P' = R sa.1 sa.2 := fun k hk sa ↦
    (hident_clean k hk sa).integral_eq.trans (hmean k hk sa)
  have hvar' : ∀ k < n, ∀ sa : S × A,
      ∫ ω', (cleanR' k sa ω' - R sa.1 sa.2) ^ 2 ∂P' ≤ σBar ^ 2 := fun k hk sa ↦ by
    have hsq := (hident_clean k hk sa).comp
      ((measurable_id.sub_const (R sa.1 sa.2)).pow_const 2)
    exact hsq.integral_eq.symm ▸ hvar k hk sa
  let projCorr (k : Fin n) (θ : Θ) : Bool := (θ.1 k).2.1
  have hprojCorr (k : Fin n) : Measurable (projCorr k) :=
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst))
  have hcorr'_meas : ∀ k < n, Measurable (corr' k) := fun k hk ↦
    (hcorr'_F k hk).mono (ℱ'.le (k + 1)) le_rfl
  have hIndep'_corr : iIndepFun (fun k : Fin n ↦ corr' k.1) P' := by
    have h := iIndepFun_snd_comp_U (P₁' := P₁') hU_meas hprojCorr hIndep_corr
    exact (show (fun k : Fin n ↦ corr' k.1) = fun k ω' ↦ projCorr k ω'.2 from by
      ext k ω'; simp [corr', k.isLt, projCorr]) ▸ h
  have hcorr'_prob : ∀ k < n, P'.real {ω' | corr' k ω' = true} = ε := fun k hk ↦ by
    have hid := identDistrib_snd_comp_U (Pmeas := Pmeas) (P₁' := P₁') hU_meas
      (hprojCorr ⟨k, hk⟩)
    have hset : {ω' : Ω' | corr' k ω' = true} =
        (fun ω' : Ω' ↦ projCorr ⟨k, hk⟩ ω'.2) ⁻¹' {true} := by
      ext ω'; simp [corr', hk, projCorr]
    have hset₂ : {ω : Ω | corr (k * τ) ω = true} =
        (fun ω : Ω ↦ projCorr ⟨k, hk⟩ (U ω)) ⁻¹' {true} := by
      ext ω; simp [projCorr, U]
    have hmeq : P' ((fun ω' : Ω' ↦ projCorr ⟨k, hk⟩ ω'.2) ⁻¹' {true}) =
        Pmeas ((fun ω : Ω ↦ projCorr ⟨k, hk⟩ (U ω)) ⁻¹' {true}) :=
      hid.measure_mem_eq (measurableSet_singleton true)
    rw [hset, measureReal_def, hmeq, ← hset₂, ← measureReal_def]
    exact hcorr_prob k hk
  have hIndep'_traj_rw : ∀ sa : S × A, IndepFun (fun ω' (k : Fin n) ↦ tr' k.1 ω')
      (fun ω' (k : Fin n) ↦ (cleanR' k.1 sa ω', corr' k.1 ω')) P' := fun sa ↦ by
    have h1 : Measurable (fun (z : Fin n → AugState P μ) (k : Fin n) ↦
        ((z k).val.1, (z k).val.2.1)) :=
      measurable_pi_iff.2 fun k ↦ augState_sa_measurable.comp (measurable_pi_apply k)
    have h2 : Measurable (fun (θ : Θ) (k : Fin n) ↦ ((θ.1 k).1 sa, (θ.1 k).2.1)) :=
      measurable_pi_iff.2 fun k ↦ (hprojClean sa k).prodMk (hprojCorr k)
    convert indepFun_prod h1 h2 (μ := P₁') (ν := Pmeas.map U) using 1 <;>
      ext ω' k <;> simp [tr', cleanR', corr', k.isLt]
  have hP'_bound := hIID (Ω' := Ω') hQ₀'_meas hQ₀'_bd htr'_F hsNext'_F hy'_F hIndep'_step
    hlaw'_step (fun _ _ _ ↦ rfl) hIndep'_clean hident'_clean hL2' hmean' hvar' hcorr'_meas
    hIndep'_corr hcorr'_prob hIndep'_traj_rw
  let Q' : ℕ → Ω' → S × A → ℝ := fun t ω' ↦ asyncQIter α γ (fun m ↦ tr' m ω')
    (fun m ↦ sNext' m ω') (fun m ↦ thresholdedReward G
      (fun j ↦ trimRewardEstimate (fun m ↦ tr' m ω') (fun m ↦ y' m ω') ε δ₁ j) m) (Q₀' ω') t
  have hQ'_F : Measurable[ℱ' n] (fun ω' ↦ Q' n ω') := by
    have hr_meas : ∀ k < n, Measurable[ℱ' (k + 1)]
        (fun ω' ↦ thresholdedReward G
          (fun m ↦ trimRewardEstimate (fun j ↦ tr' j ω') (fun j ↦ y' j ω') ε δ₁ m) k) := by
      intro k hk
      have htrim := measurable_trimRewardEstimate ε δ₁ k
        (fun m hm ↦ (htr'_F m (hm.trans_lt hk)).mono (ℱ'.mono (Nat.add_le_add_right hm 1)) le_rfl)
        (fun m hm ↦ (hy'_F m (hm.trans_lt hk)).mono (ℱ'.mono (Nat.add_le_add_right hm 1)) le_rfl)
      have hthr_map : Measurable (fun x : ℝ ↦ if |x| > G k then (0 : ℝ) else x) :=
        Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
          measurable_const measurable_id
      rw [show (fun ω' ↦ thresholdedReward G (fun m ↦ trimRewardEstimate (fun j ↦ tr' j ω')
          (fun j ↦ y' j ω') ε δ₁ m) k) = (fun x : ℝ ↦ if |x| > G k then (0 : ℝ) else x) ∘
          (fun ω' ↦ trimRewardEstimate (fun j ↦ tr' j ω') (fun j ↦ y' j ω') ε δ₁ k) from
        funext fun ω' ↦ thresholdedReward_def _ _ _]
      exact hthr_map.comp htrim
    exact measurable_asyncQIter_of_adapted α γ hQ₀'_meas htr'_F hsNext'_F hr_meas le_rfl
  let E' : Set Ω' := {ω' | ¬ (qNorm (Q' n ω' - Qstar) ≤ c₀ * qNorm (Q₀' ω' - Qstar) + c_tail)}
  have hE'_eq : E' = {ω' | ¬ (‖Q' n ω' - Qstar‖ ≤ c₀ * ‖Q₀' ω' - Qstar‖ + c_tail)} := by
    ext ω'; simp [E', qNorm_eq_norm]
  have hE'_meas : MeasurableSet E' := by
    have hLHS : Measurable (fun ω' ↦ qNorm (Q' n ω' - Qstar)) :=
      measurable_qNorm ((hQ'_F.mono (ℱ'.le n) le_rfl).sub_const Qstar)
    have hRHS : Measurable (fun ω' ↦ c₀ * qNorm (Q₀' ω' - Qstar) + c_tail) :=
      (measurable_const.mul (measurable_qNorm
        ((hQ₀'_meas.mono (ℱ'.le 0) le_rfl).sub_const Qstar))).add_const c_tail
    exact (measurableSet_le hLHS hRHS).compl
  have hτ_pos : 0 < τ := augBlockLen_pos P μ hIrr T δ
  have hsub_map : {ω | ¬ (‖Q T ω - Qstar‖ ≤ c₀ * ‖Q₀ ω - Qstar‖ + c_tail)} ⊆
      {ω | (subsampledPath τ n (fun t ↦ Z t ω), U ω) ∈ E'} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, hE'_eq, Set.mem_ofPred_eq]
    let ω' : Ω' := (subsampledPath τ n (fun t ↦ Z t ω), U ω)
    have hQ₀_eq : Q₀' ω' = Q₀ ω := by
      have hbd : qNorm (Q₀ ω) ≤ B₀ := (qNorm_eq_norm (Q₀ ω)).symm ▸ hQ₀_bd ω
      simp [Q₀', ω', U, hbd]
    have htr_eq : ∀ m < n, tr' m ω' = tr (m * τ) ω := fun m hm ↦ by
      simp [tr', hm, ω', subsampledPath_apply, tr]
    have hsNext_eq : ∀ m < n, sNext' m ω' = sNext (m * τ) ω := fun m hm ↦ by
      simp [sNext', hm, ω', subsampledPath_apply, sNext]
    have hy_m_eq : ∀ m < n, y' m ω' = y (m * τ) ω := fun m hm ↦ by
      have hcm : corr' m ω' = corr (m * τ) ω := by simp [corr', hm, ω', U]
      have hcl : cleanR' m (tr' m ω') ω' = cleanR (m * τ) (tr (m * τ) ω) ω := by
        rw [htr_eq m hm]; simp [cleanR', hm, ω', U]
      have hadv : advR' m ω' = advR (m * τ) ω :=
        (show advR' m ω' = advFn ⟨m, hm⟩ (fun i ↦ Z (i.1.1 * τ) ω) (U ω) from by
          simp only [advR', hm, dite_true, ω', subsampledPath_apply]).trans
          (hadvR ⟨m, hm⟩ ω).symm
      dsimp only [y']
      rw [hcm, hcl, hadv]
      exact (hy_eq m hm ω).symm
    have hr_eq : ∀ m < n, thresholdedReward G
        (fun j ↦ trimRewardEstimate (fun j' ↦ tr' j' ω') (fun j' ↦ y' j' ω') ε δ₁ j) m =
        thresholdedReward (fun j ↦ G (j / τ))
          (subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁) (m * τ) :=
      fun m hm ↦ by
        have hr_m : trimRewardEstimate (fun j' ↦ tr' j' ω') (fun j' ↦ y' j' ω') ε δ₁ m =
            subsampledTrimRewardEstimate τ (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ (m * τ) := by
          rw [subsampledTrimRewardEstimate_mul_eq hτ_pos]
          exact trimRewardEstimate_congr_le ε δ₁ m (fun j hj ↦ htr_eq j (hj.trans_lt hm))
            (fun j hj ↦ hy_m_eq j (hj.trans_lt hm))
        rw [thresholdedReward_def, thresholdedReward_def, Nat.mul_div_cancel _ hτ_pos, hr_m]
    have hQ_eq : Q' n ω' = Q T ω := by
      dsimp only [Q', Q]
      rw [hT_eq, subsampledAsyncQIter_mul_eq_asyncQIter α γ hτ_pos]
      exact asyncQIter_congr_lt α γ hQ₀_eq htr_eq hsNext_eq hr_eq n le_rfl
    rwa [hQ_eq, hQ₀_eq]
  have hcoup_prod := measureReal_subsampled_prod_le_iid_prod_add_of_indep P μ hIrr Z hZ U
    hU_meas τ n hIndep_sub_U hE'_meas
  have herr_le : ((n - 1 : ℕ) : ℝ) *
      kernelMixingDist (augTransitionKernel P μ) (augStationaryMeasure P μ hIrr) τ ≤
      if augMixingTime P μ hIrr = 0 then 0 else δ / 2 :=
    coupling_error_augBlockLen_le P μ hIrr hAp hT_ge hδ0 hδ1
      ((Nat.le_div_iff_mul_le hτ_pos).mpr hT_eq.ge)
  refine ((measureReal_mono hsub_map (measure_ne_top Pmeas _)).trans hcoup_prod).trans ?_
  rw [hE'_eq]
  exact add_le_add hP'_bound herr_le

end ProductSpaceReduction

end Papers.arxiv_2509_08933

end
end
