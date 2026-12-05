module

/- Source paper attribution (adapted work):
   Title: "Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked
     Hawkes Processes"
   Authors: Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk
   Source: arXiv:2510.24293 (arXiv:2510.24293v1), https://arxiv.org/abs/2510.24293
   Copyright © 2025 Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and
     Anatoliy Swishchuk.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code (including Section 5 disclaimer of warranties, provided without warranties):
     https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
     from the source preprint above. No endorsement by the original authors is implied. -/

public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.PointProcess.HawkesCluster.DyadicBridge
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Continuous-Time Doob $L^2$ Maximal Inequality and Random-Index SLLN Transfer

Derives the continuous-time Doob $L^2$ maximal inequality for almost-surely right-continuous
martingales on $[0, T]$ by dyadic discretization, together with a random-index strong-law
transfer principle in probability for stopped sums (`arXiv:2510.24293v1`).

## Main declarations

- `integrable_sSup_Icc_sq`: $P$-integrability of $\sup_{t \in [0, T]} M_t^2$.
- `integral_sSup_Icc_sq_le_four_mul`: continuous-time Doob $L^2$ maximal inequality
  $\mathbb{E}[\sup_{t \in [0, T]} M_t^2] \le 4\,\mathbb{E}[M_T^2]$.
- `tendstoInMeasure_inv_mul_stopped_sum_of_strong_law`: transfer of an a.s. SLLN to convergence
  in probability of $T^{-1} \sum_{k < \tau_T} Z_k$.

## Source correspondence

`arXiv:2510.24293v1`:
- Section 3, Lemma 3.6 `(3.31)`: `integral_sSup_Icc_sq_le_four_mul`.
- Sections 4.2–4.3:
  `tendstoInMeasure_inv_mul_stopped_sum_of_strong_law` and `integral_sSup_Icc_sq_le_four_mul`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_24293

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section Helpers

private lemma measurable_stopped_sum {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k)) {τ : Ω → ℕ} (hτ : Measurable τ) :
    Measurable (fun ω ↦ ∑ k ∈ Finset.range (τ ω), Z k ω) := fun s hs ↦ by
  have heq : (fun ω ↦ ∑ k ∈ Finset.range (τ ω), Z k ω) ⁻¹' s =
      ⋃ n : ℕ, (τ ⁻¹' {n}) ∩ ((fun ω ↦ ∑ k ∈ Finset.range n, Z k ω) ⁻¹' s) := by ext ω; simp
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (hτ (measurableSet_singleton n)).inter
    ((Finset.measurable_sum (Finset.range n) fun k _ ↦ hZ k) hs)

private lemma dyadicGrid_min_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    Monotone (fun j ↦ dyadicGrid T n (min j (2 ^ n))) :=
  (monotone_nat_of_le_succ (dyadicGrid_mono hT n)).comp fun _ _ h ↦ min_le_min_right (2 ^ n) h

private lemma dyadicGrid_min_step (T : ℝ) (n j : ℕ) :
    dyadicGrid T n (min j (2 ^ n)) = dyadicGrid T (n + 1) (min (2 * j) (2 ^ (n + 1))) := by
  rw [dyadicGrid_def, dyadicGrid_def, pow_succ' 2 n, Nat.mul_min_mul_left,
    Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  ring

private lemma tendsto_partialSups_sq_sSup_Icc_of_rightCont (u : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ t ∈ Icc 0 T, ContinuousWithinAt u (Ici t) t)
    (hfin : (⨆ n : ℕ, ENNReal.ofReal
      (partialSups (fun j ↦ ‖u (dyadicGrid T n (min j (2 ^ n)))‖) (2 ^ n) ^ 2)) < ⊤) :
    Tendsto (fun n ↦ partialSups (fun j ↦ ‖u (dyadicGrid T n (min j (2 ^ n)))‖) (2 ^ n) ^ 2)
      atTop (𝓝 (sSup ((fun t ↦ (u t) ^ 2) '' Icc 0 T))) := by
  let τ (n j : ℕ) : ℝ := dyadicGrid T n (min j (2 ^ n))
  let s (n : ℕ) : ℝ := partialSups (fun j ↦ ‖u (τ n j)‖) (2 ^ n)
  have hs_nn (n : ℕ) : 0 ≤ s n := by
    dsimp only [s]; exact (norm_nonneg _).trans (le_partialSups (fun j ↦ ‖u (τ n j)‖) (2 ^ n))
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [s]; rw [partialSups_apply, partialSups_apply]
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    dsimp only [τ]; rw [dyadicGrid_min_step T n j]
    exact Finset.le_sup' (f := fun i ↦ ‖u (dyadicGrid T (n + 1) (min i (2 ^ (n + 1))))‖)
      (by simp only [Finset.mem_Iic, pow_succ'] at hj ⊢; exact Nat.mul_le_mul_left 2 hj)
  have hbdd_seq : BddAbove (range fun n : ℕ ↦ s n ^ 2) := by
    refine ⟨(⨆ n : ℕ, ENNReal.ofReal (s n ^ 2)).toReal, ?_⟩; rintro _ ⟨n, rfl⟩
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.toReal_mono hfin.ne (le_iSup (fun m : ℕ ↦ ENNReal.ofReal (s m ^ 2)) n)
  let U : ℝ := ⨆ n : ℕ, s n ^ 2
  have hpt_le (t : ℝ) (ht : t ∈ Icc 0 T) : (u t) ^ 2 ≤ U := by
    rcases ht.2.eq_or_lt with hteq | htT
    · rw [hteq]
      have h1 : ‖u (τ 0 (2 ^ 0))‖ ≤ s 0 := le_partialSups (fun j ↦ ‖u (τ 0 j)‖) (2 ^ 0)
      have h2 : (u T) ^ 2 = ‖u (τ 0 (2 ^ 0))‖ ^ 2 := by
        have hlast : τ 0 (2 ^ 0) = T := by dsimp [τ]; rw [min_self, dyadicGrid_def]; simp
        rw [hlast, Real.norm_eq_abs, sq_abs]
      exact (h2 ▸ pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_ciSup hbdd_seq 0)
    · have hT_pos : 0 < T := ht.1.trans_lt htT
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp ((hc t ht).pow 2) ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hT_pos) (by norm_num : (2 : ℝ)⁻¹ < 1)
      let step : ℝ := (2 : ℝ)⁻¹ ^ n * T
      have hstep_pos : 0 < step := mul_pos (by positivity) hT_pos
      have ht_div_lt : t / step < ((2 ^ n : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, div_lt_iff₀ hstep_pos]
        have hprod : (2 : ℝ) ^ n * step = T := by
          dsimp [step]; rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero n (two_ne_zero' ℝ))]
        linarith
      let k : ℕ := ⌊t / step⌋₊ + 1
      have hk_le : k ≤ 2 ^ n :=
        Nat.succ_le_of_lt ((Nat.floor_lt (div_nonneg ht.1 hstep_pos.le)).mpr ht_div_lt)
      have ht_lt_k : t < (k : ℝ) * step := (div_lt_iff₀ hstep_pos).mp
        (by dsimp [k]; push_cast; exact Nat.lt_floor_add_one (t / step))
      have hk_sub : (k : ℝ) * step - t ≤ step := by
        have hle1 := (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg ht.1 hstep_pos.le))
        dsimp [k]; push_cast; linarith
      have hτk : τ n k = (k : ℝ) * step := by
        dsimp [τ, step]; rw [min_eq_left hk_le, dyadicGrid_def]; ring
      have hdist : dist (τ n k) t < δ := by
        rw [Real.dist_eq, hτk, abs_of_nonneg (by linarith)]
        exact hk_sub.trans_lt ((lt_div_iff₀ hT_pos).mp hn)
      have hval := abs_lt.mp (by simpa [Real.dist_eq] using hclose (hτk ▸ ht_lt_k.le) hdist)
      have hk_U : (u (τ n k)) ^ 2 ≤ U := by
        have hle_sup : ‖u (τ n k)‖ ≤ s n := by
          dsimp only [s]; rw [partialSups_apply]
          exact Finset.le_sup' (f := fun j ↦ ‖u (τ n j)‖) (Finset.mem_Iic.mpr hk_le)
        exact ((by simpa [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) hle_sup 2 : (u (τ n k)) ^ 2 ≤ s n ^ 2)).trans
          (le_ciSup hbdd_seq n)
      linarith [hval.1]
  have hbdd_Icc : BddAbove ((fun t ↦ (u t) ^ 2) '' Icc 0 T) :=
    ⟨U, by rintro _ ⟨t, ht, rfl⟩; exact hpt_le t ht⟩
  have hs_le (n : ℕ) : s n ^ 2 ≤ sSup ((fun t ↦ (u t) ^ 2) '' Icc 0 T) := by
    dsimp only [s]; rw [partialSups_apply]
    obtain ⟨j₀, _, hsup_eq⟩ := Finset.exists_mem_eq_sup' (s := Finset.Iic (2 ^ n))
      Finset.nonempty_Iic (fun j ↦ ‖u (τ n j)‖)
    rw [hsup_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      le_csSup hbdd_Icc ⟨τ n j₀, dyadicGrid_mem_Icc hT n (min_le_right j₀ (2 ^ n)), rfl⟩
  have hSlim_eq : sSup ((fun t ↦ (u t) ^ 2) '' Icc 0 T) = U :=
    le_antisymm (csSup_le ⟨(u 0) ^ 2, 0, ⟨le_rfl, hT⟩, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hpt_le t ht)) (ciSup_le hs_le)
  rw [hSlim_eq]
  exact tendsto_atTop_ciSup (fun i j hij ↦ pow_le_pow_left₀ (hs_nn i) (hs_mono hij) 2) hbdd_seq

private lemma integrable_and_integral_sSup_Icc_sq_le_four_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} (hM : Martingale M ℱ P) {T : ℝ} (hT : 0 ≤ T)
    (hMT : MemLp (M T) 2 P)
    (hc : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, ContinuousWithinAt (fun s ↦ M s ω) (Ici t) t) :
    Integrable (fun ω ↦ sSup ((fun t ↦ (M t ω) ^ 2) '' Icc 0 T)) P ∧
      ∫ ω, sSup ((fun t ↦ (M t ω) ^ 2) '' Icc 0 T) ∂P ≤ 4 * ∫ ω, (M T ω) ^ 2 ∂P := by
  let τ (n j : ℕ) : ℝ := dyadicGrid T n (min j (2 ^ n))
  have hτ_last (n : ℕ) : τ n (2 ^ n) = T := by simp [τ]
  let g (n j : ℕ) (ω : Ω) : ℝ := ‖M (τ n j) ω‖
  let S (n : ℕ) : Ω → ℝ := partialSups (g n) (2 ^ n)
  let 𝒢 (n : ℕ) : Filtration ℕ mΩ :=
    ⟨fun j ↦ ℱ (τ n j), fun _ _ hij ↦ ℱ.mono (dyadicGrid_min_mono hT n hij), fun _ ↦ ℱ.le _⟩
  have hMn (n : ℕ) : Martingale (fun j ↦ M (τ n j)) (𝒢 n) P :=
    ⟨fun _ ↦ hM.stronglyAdapted _, fun _ _ hij ↦ hM.condExp_ae_eq (dyadicGrid_min_mono hT n hij)⟩
  have hSn_eval (n : ℕ) (ω : Ω) : S n ω = partialSups (fun j ↦ g n j ω) (2 ^ n) :=
    Pi.partialSups_apply (g n) (2 ^ n) ω
  have hSn_nn (n : ℕ) (ω : Ω) : 0 ≤ S n ω :=
    (hSn_eval n ω).symm ▸ (norm_nonneg _).trans (le_partialSups (fun j ↦ g n j ω) (2 ^ n))
  have hSn_sm (n : ℕ) : StronglyMeasurable (S n) := by
    rw [show S n = partialSups (g n) (2 ^ n) from rfl, partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦
      ((hM.stronglyAdapted (τ n j)).mono (ℱ.le _)).norm
  have hSn_lp (n : ℕ) : MemLp (S n) 2 P := by
    rw [show S n = partialSups (g n) (2 ^ n) from rfl, partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun h ↦ MemLp h 2 P) (fun _ hf _ hg ↦ hf.sup hg)
      fun j hj ↦ (hMn n).norm.memLp_of_le (Finset.mem_Iic.mp hj)
        (.of_forall fun _ ↦ norm_nonneg _) one_le_two
        (by simpa only [g, hτ_last] using hMT.norm)
  have hSn_bound (n : ℕ) : ∫ ω, S n ω ^ 2 ∂P ≤ 4 * ∫ ω, (M T ω) ^ 2 ∂P := by
    simpa only [S, g, hτ_last, Real.norm_eq_abs, sq_abs] using
      (hMn n).integral_sq_partialSups_norm_le (2 ^ n) (by simpa only [hτ_last] using hMT)
  have hSn_mono (ω : Ω) : Monotone (fun n ↦ S n ω) := monotone_nat_of_le_succ fun n ↦ by
    rw [hSn_eval n ω, hSn_eval (n + 1) ω, partialSups_apply, partialSups_apply]
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    dsimp only [g, τ]; rw [dyadicGrid_min_step T n j]
    exact Finset.le_sup' (f := fun i ↦ ‖M (dyadicGrid T (n + 1) (min i (2 ^ (n + 1)))) ω‖)
      (by simp only [Finset.mem_Iic, pow_succ'] at hj ⊢; exact Nat.mul_le_mul_left 2 hj)
  have hlint_sup : ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal (S n ω ^ 2)) ∂P ≤
      ENNReal.ofReal (4 * ∫ ω, (M T ω) ^ 2 ∂P) := by
    rw [lintegral_iSup (fun n ↦ ((hSn_sm n).measurable.pow_const 2).ennreal_ofReal)
      (fun i j hij ω ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (hSn_nn i ω) (hSn_mono ω hij) 2))]
    exact iSup_le fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hSn_lp n).integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hSn_bound n)
  have hfin_ae : ∀ᵐ ω ∂P, (⨆ n : ℕ, ENNReal.ofReal (S n ω ^ 2)) < ⊤ :=
    ae_lt_top (.iSup fun n ↦ ((hSn_sm n).measurable.pow_const 2).ennreal_ofReal)
      (hlint_sup.trans_lt ENNReal.ofReal_lt_top).ne
  let S_lim (ω : Ω) : ℝ := sSup ((fun t ↦ (M t ω) ^ 2) '' Icc 0 T)
  have hae_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω ^ 2) atTop (𝓝 (S_lim ω)) := by
    filter_upwards [hc, hfin_ae] with ω hω hfin
    have hfin' : (⨆ n : ℕ, ENNReal.ofReal
        (partialSups (fun j ↦ ‖M (dyadicGrid T n (min j (2 ^ n))) ω‖) (2 ^ n) ^ 2)) < ⊤ := by
      simpa only [hSn_eval, g, τ] using hfin
    simpa only [hSn_eval, g, τ] using
      tendsto_partialSups_sq_sSup_Icc_of_rightCont (fun s ↦ M s ω) hT hω hfin'
  have hS_aem : AEStronglyMeasurable S_lim P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ ((hSn_sm n).pow 2).aestronglyMeasurable) hae_tendsto
  have hae_ofReal : (fun ω ↦ ENNReal.ofReal (S_lim ω)) =ᵐ[P]
      fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (S n ω ^ 2) :=
    hae_tendsto.mono fun ω hω ↦ tendsto_nhds_unique
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω)
      (tendsto_atTop_iSup fun i j hij ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (hSn_nn i ω) (hSn_mono ω hij) 2))
  have hSlim_nn : ∀ᵐ ω ∂P, 0 ≤ S_lim ω :=
    hae_tendsto.mono fun ω hω ↦ ge_of_tendsto' hω fun n ↦ sq_nonneg (S n ω)
  have hlint_Slim :
      ∫⁻ ω, ENNReal.ofReal (S_lim ω) ∂P ≤ ENNReal.ofReal (4 * ∫ ω, (M T ω) ^ 2 ∂P) :=
    (lintegral_congr_ae hae_ofReal).trans_le hlint_sup
  have hint_Slim : Integrable S_lim P :=
    ⟨hS_aem, (hasFiniteIntegral_iff_ofReal hSlim_nn).mpr
      (hlint_Slim.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint_Slim, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint_Slim hSlim_nn]

/-- Integrability of the running squared supremum `sSup ((fun t ↦ (M t ω) ^ 2) '' Icc 0 T)`
for an a.s. right-continuous square-integrable martingale `M` on `[0, T]`. -/
theorem integrable_sSup_Icc_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} (hM : Martingale M ℱ P)
    {T : ℝ} (hT : 0 ≤ T) (hMT : MemLp (M T) 2 P)
    (hc : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, ContinuousWithinAt (fun s ↦ M s ω) (Ici t) t) :
    Integrable (fun ω ↦ sSup ((fun t ↦ (M t ω) ^ 2) '' Icc 0 T)) P :=
  (integrable_and_integral_sSup_Icc_sq_le_four_mul hM hT hMT hc).1

/-- Continuous-time Doob `L²` maximal inequality on `[0, T]` for a.s. right-continuous
martingales: `∫ sSup_{t ∈ [0, T]} (M t)^2 ∂P ≤ 4 ∫ (M T)^2 ∂P`. -/
theorem integral_sSup_Icc_sq_le_four_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} (hM : Martingale M ℱ P)
    {T : ℝ} (hT : 0 ≤ T) (hMT : MemLp (M T) 2 P)
    (hc : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, ContinuousWithinAt (fun s ↦ M s ω) (Ici t) t) :
    ∫ ω, sSup ((fun t ↦ (M t ω) ^ 2) '' Icc 0 T) ∂P ≤ 4 * ∫ ω, (M T ω) ^ 2 ∂P :=
  (integrable_and_integral_sSup_Icc_sq_le_four_mul hM hT hMT hc).2

private lemma aestronglyMeasurable_stopped_sum_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ℕ → Ω → ℝ} (hZ : ∀ k, AEMeasurable (Z k) P)
    {τ : Ω → ℕ} (hτ : AEMeasurable τ P) (T : ℝ) :
    AEStronglyMeasurable (fun ω ↦ (∑ k ∈ Finset.range (τ ω), Z k ω) / T) P := by
  let Z' : ℕ → Ω → ℝ := fun k ↦ (hZ k).mk (Z k)
  let τ' : Ω → ℕ := hτ.mk τ
  have hm : Measurable (fun ω ↦ (∑ k ∈ Finset.range (τ' ω), Z' k ω) / T) :=
    (measurable_stopped_sum (fun k ↦ (hZ k).measurable_mk) hτ.measurable_mk).div_const T
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hτ.ae_eq_mk, ae_all_iff.mpr fun k ↦ (hZ k).ae_eq_mk] with ω hτω hZω
  simp only [τ', Z', ← hτω]
  exact congrArg (· / T) (Finset.sum_congr rfl fun k _ ↦ (hZω k).symm)

/-- Random-index strong-law transfer in probability: if `n⁻¹ ∑_{k < n} Z_k → μ` almost surely
and `T⁻¹ τ_T → c ≥ 0` in probability, then `T⁻¹ ∑_{k < τ_T} Z_k → c * μ` in probability as
`T → ∞`. -/
theorem tendstoInMeasure_inv_mul_stopped_sum_of_strong_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ : ∀ k, AEMeasurable (Z k) P)
    {τ : ℝ → Ω → ℕ} (hτ : ∀ T > 0, AEMeasurable (τ T) P)
    {μ c : ℝ} (hc : 0 ≤ c)
    (hSLLN : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Z k ω) / (n : ℝ)) atTop (𝓝 μ))
    (hτ_lim : TendstoInMeasure P (fun T ω ↦ (τ T ω : ℝ) / T) atTop (fun _ ↦ c)) :
    TendstoInMeasure P (fun T ω ↦ (∑ k ∈ Finset.range (τ T ω), Z k ω) / T)
      atTop (fun _ ↦ c * μ) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [tendsto_iff_seq_tendsto]
  intro T_seq hT_seq
  let T' : ℕ → ℝ := fun m ↦ max (T_seq m) 1
  have hT'_pos (m : ℕ) : 0 < T' m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT'_eq : T' =ᶠ[atTop] T_seq := by
    filter_upwards [hT_seq (eventually_ge_atTop 1)] with m hm; exact max_eq_left hm
  have hT'_atTop : Tendsto T' atTop atTop := hT_seq.congr' hT'_eq.symm
  let f : ℕ → Ω → ℝ := fun m ω ↦ (∑ k ∈ Finset.range (τ (T' m) ω), Z k ω) / T' m
  have hf_aem (m : ℕ) : AEStronglyMeasurable (f m) P :=
    aestronglyMeasurable_stopped_sum_div hZ (hτ (T' m) (hT'_pos m)) (T' m)
  have hf_lim : TendstoInMeasure P f atTop (fun _ ↦ c * μ) := by
    rw [exists_seq_tendstoInMeasure_atTop_iff hf_aem]
    intro ns hns
    have hsub_τ : TendstoInMeasure P
        (fun i ω ↦ (τ (T' (ns i)) ω : ℝ) / T' (ns i)) atTop (fun _ ↦ c) :=
      hτ_lim.comp (hT'_atTop.comp hns.tendsto_atTop)
    obtain ⟨ns', hns', hae_τ⟩ := hsub_τ.exists_seq_tendsto_ae
    refine ⟨ns', hns', ?_⟩
    have hs_atTop : Tendsto (fun i ↦ T' (ns (ns' i))) atTop atTop :=
      hT'_atTop.comp (hns.tendsto_atTop.comp hns'.tendsto_atTop)
    filter_upwards [hSLLN, hae_τ] with ω hω_slln hω_τ
    let s : ℕ → ℝ := fun i ↦ T' (ns (ns' i))
    rcases hc.eq_or_lt with rfl | hc_pos
    · rw [zero_mul]
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hω_slln (Metric.ball_mem_nhds μ zero_lt_one))
      let M₀ : ℝ := Finset.sup' (Finset.range (N + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun n ↦ |∑ k ∈ Finset.range n, Z k ω|
      let B : ℝ := max (|μ| + 1) M₀
      have hB (n : ℕ) : |∑ k ∈ Finset.range n, Z k ω| ≤ B * (n : ℝ) := by
        by_cases hn : n < N
        · rcases n with _ | m
          · simp
          · calc |∑ k ∈ Finset.range (m + 1), Z k ω|
                ≤ M₀ := Finset.le_sup' (f := fun j ↦ |∑ k ∈ Finset.range j, Z k ω|)
                  (Finset.mem_range.mpr (by omega))
              _ ≤ B * 1 := by simpa only [mul_one] using le_max_right (|μ| + 1) M₀
              _ ≤ B * ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left
                  (by exact_mod_cast Nat.succ_pos m) (le_trans (by positivity) (le_max_left _ _))
        · rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).eq_or_lt with h0 | hn_gt
          · rw [show n = 0 by exact_mod_cast h0.symm]; simp
          · have hdist : dist ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ)) μ < 1 :=
              hN n (not_lt.mp hn)
            rw [Real.dist_eq] at hdist
            have hdiv : |(∑ k ∈ Finset.range n, Z k ω) / (n : ℝ)| ≤ |μ| + 1 := by
              linarith [abs_sub_abs_le_abs_sub ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ)) μ]
            rw [abs_div, abs_of_pos hn_gt, div_le_iff₀ hn_gt] at hdiv
            exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_gt.le)
      have hs_pos (i : ℕ) : 0 < s i := hT'_pos (ns (ns' i))
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun i ↦ ?_) (by simpa only [mul_zero] using hω_τ.const_mul B))
      dsimp only [f, s]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hs_pos i), mul_div_assoc',
        div_le_div_iff_of_pos_right (hs_pos i)]
      exact hB (τ (s i) ω)
    · have hτ_real_atTop : Tendsto (fun i ↦ (τ (s i) ω : ℝ)) atTop atTop := by
        have hge : ∀ᶠ i in atTop, c / 2 ≤ (τ (s i) ω : ℝ) / s i :=
          hω_τ (Ici_mem_nhds (half_lt_self hc_pos))
        refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (half_pos hc_pos) hs_atTop)
        filter_upwards [hge] with i hi
        exact (le_div_iff₀ (hT'_pos (ns (ns' i)))).mp hi
      have hmean : Tendsto
          (fun i ↦ (∑ k ∈ Finset.range (τ (s i) ω), Z k ω) / (τ (s i) ω : ℝ)) atTop (𝓝 μ) :=
        hω_slln.comp (tendsto_natCast_atTop_iff.mp hτ_real_atTop)
      refine (hω_τ.mul hmean).congr' ?_
      filter_upwards [hτ_real_atTop (eventually_gt_atTop 0)] with i hi_pos
      dsimp [f, s]; rw [mul_comm, div_mul_div_cancel₀ hi_pos.ne']
  refine ((tendstoInMeasure_iff_norm.mp hf_lim) ε hε).congr' ?_
  filter_upwards [hT'_eq] with m hm; dsimp [f]; rw [hm]

end Helpers

end Papers.arxiv_2510_24293
