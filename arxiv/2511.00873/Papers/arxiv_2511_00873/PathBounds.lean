module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Puhalskii, "On tightness and exponential
   tightness in generalised Jackson networks", arXiv:2511.00873,
   https://arxiv.org/abs/2511.00873. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00873.Model

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Renewal.ElementaryTheorem

/-!
# Pathwise Lyapunov Contraction, Busy-Time Occupation, and Oscillation Decomposition

This module proves the core pathwise and probabilistic reduction bounds for stationary subcritical
generalised Jackson networks (`IsStationarySubcriticalGJN`), supporting the tightness and
exponential-tightness proofs for A. Puhalskii, *"On tightness and exponential tightness in
generalised Jackson networks"* (`arXiv:2511.00873`, Section 3 `\label{sec:aux-results}` and
Section 4, *"Proof of the main results."*):

1. **Idle-time regulator dichotomy and $w$-weighted Lyapunov contraction**:
   `IsStationarySubcriticalGJN.lyapWeight_le_of_horizon` bounds the $w$-weighted Lyapunov norm
   $W(L) = \max_k \hat{Q}_k(L) / w_k$ at any horizon $L \ge 0$ in terms of $W(0)$, the effective
   drift lower bound $c$, the routing contraction slack $\delta$, and the finite-horizon centered
   oscillation $E(L)$.
2. **Stationary geometric telescoping**:
   `IsStationarySubcriticalGJN.measureReal_lyapWeight_ge_le_tsum_oscillation` and
   `IsStationarySubcriticalGJN.measureReal_Q_ge_le_tsum_oscillation` telescope the horizon bound
   along geometric thresholds $(1 + \delta/2)^m y$ using stationarity of $Q(\cdot)$.
3. **Busy-time occupation bound**:
   `IsStationarySubcriticalGJN.measure_busy_residual_gt_le_equilibriumExcessLaw` and
   `IsStationarySubcriticalGJN.measure_servGap_zero_gt_le` bound the stationary busy residual
   service tail and initial service delay tail by the generic service law and its equilibrium
   excess law via the elementary renewal theorem.
4. **Primitive oscillation decomposition and centered increments**:
   `IsStationarySubcriticalGJN.measureReal_oscillation_ge_le` splits the oscillation tail into
   eight primitive maximal-partial-sum and initial-delay events, accompanied by measurability,
   independence, identical-distribution, and zero-mean lemmas for the centered increments.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_00873

section LyapunovContraction

namespace IsStationarySubcriticalGJN

variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {net : GeneralizedJacksonNetwork K Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (hnet : IsStationarySubcriticalGJN net P)

include hnet

omit [IsProbabilityMeasure P] hnet in
private lemma netInputIncrement_zero_expand (t : ℝ≥0) (ω : Ω) (k : Fin K) :
    net.netInputIncrement P 0 t ω k =
      (net.centeredArr P k t ω - net.centeredArr P k 0 ω) +
        ∑ l : Fin K, (net.centeredRoute P l k (net.D l t ω) ω -
          net.centeredRoute P l k (net.D l 0 ω) ω) +
        ∑ l : Fin K, net.routingMatrix P l k *
          (net.centeredDep P l t ω - net.centeredDep P l 0 ω) -
        (net.centeredDep P k t ω - net.centeredDep P k 0 ω) := by
  rw [net.netInputIncrement_zero_eq, net.centeredQ_def, net.centeredQ_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

private lemma bddAbove_abs_netInputIncrement (L : ℝ≥0) (ω : Ω) (k : Fin K) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) L ↦
      |net.netInputIncrement P 0 t.1 ω k|) := by
  have hQ := fun l ↦ hnet.Q_path_measurable l ω
  have hP_nn : ∀ l, 0 ≤ net.routingMatrix P l k := fun l ↦ hnet.isSubstochasticRouting.nonneg l k
  have habs : ∀ {a b A B : ℝ}, 0 ≤ a → a ≤ A → 0 ≤ b → b ≤ B → |a - b| ≤ A + B :=
    fun {a b _ _} ha hA hb hB ↦ by
      have h := abs_sub a b; rw [abs_of_nonneg ha, abs_of_nonneg hb] at h; linarith
  refine ⟨(net.A k L ω : ℝ) + net.arrRate P k * (L : ℝ) + |net.centeredArr P k 0 ω| +
    ∑ l : Fin K, ((net.S l L ω : ℝ) + net.routingMatrix P l k * (net.S l L ω : ℝ) +
      |net.centeredRoute P l k (net.D l 0 ω) ω|) +
    ∑ l : Fin K, net.routingMatrix P l k *
      ((net.S l L ω : ℝ) + net.servRate P l * (L : ℝ) + |net.centeredDep P l 0 ω|) +
    ((net.S k L ω : ℝ) + net.servRate P k * (L : ℝ) + |net.centeredDep P k 0 ω|), ?_⟩
  rintro _ ⟨⟨t, _, htL⟩, rfl⟩
  have hD_le : ∀ l, (net.D l t ω : ℝ) ≤ (net.S l L ω : ℝ) := fun l ↦ by
    exact_mod_cast monotone_renewalCountNat (net.servGap l) ω ((net.busyTime_le (hQ l) t).trans htL)
  have hcA : |net.centeredArr P k t ω - net.centeredArr P k 0 ω| ≤
      (net.A k L ω : ℝ) + net.arrRate P k * (L : ℝ) + |net.centeredArr P k 0 ω| := by
    have hA_le : (net.A k t ω : ℝ) ≤ (net.A k L ω : ℝ) := by
      exact_mod_cast monotone_renewalCountNat (net.arrGap k) ω htL
    have h1 : |net.centeredArr P k t ω| ≤ (net.A k L ω : ℝ) + net.arrRate P k * (L : ℝ) := by
      rw [GeneralizedJacksonNetwork.centeredArr_apply]
      exact habs (Nat.cast_nonneg _) hA_le (mul_nonneg (hnet.arrRate_pos k).le t.2)
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htL) (hnet.arrRate_pos k).le)
    linarith [abs_sub (net.centeredArr P k t ω) (net.centeredArr P k 0 ω)]
  have hcD : ∀ l, |net.centeredDep P l t ω - net.centeredDep P l 0 ω| ≤
      (net.S l L ω : ℝ) + net.servRate P l * (L : ℝ) + |net.centeredDep P l 0 ω| := fun l ↦ by
    have h1 : |net.centeredDep P l t ω| ≤ (net.S l L ω : ℝ) + net.servRate P l * (L : ℝ) := by
      rw [GeneralizedJacksonNetwork.centeredDep_apply, GeneralizedJacksonNetwork.centeredServ_apply]
      exact habs (Nat.cast_nonneg _)
        (by simpa only [GeneralizedJacksonNetwork.D_apply] using hD_le l)
        (mul_nonneg (hnet.servRate_pos l).le (net.busyTime l t ω).2)
        (mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr ((net.busyTime_le (hQ l) t).trans htL)) (hnet.servRate_pos l).le)
    linarith [abs_sub (net.centeredDep P l t ω) (net.centeredDep P l 0 ω)]
  have hcR : ∀ l, |net.centeredRoute P l k (net.D l t ω) ω -
      net.centeredRoute P l k (net.D l 0 ω) ω| ≤
      (net.S l L ω : ℝ) + net.routingMatrix P l k * (net.S l L ω : ℝ) +
        |net.centeredRoute P l k (net.D l 0 ω) ω| := fun l ↦ by
    have h1 := habs (Nat.cast_nonneg _)
      ((Nat.cast_le.mpr (net.Phi_le l k (net.D l t ω) ω)).trans (hD_le l))
      (mul_nonneg (hP_nn l) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left (hD_le l) (hP_nn l))
    rw [← GeneralizedJacksonNetwork.centeredRoute_apply] at h1
    linarith [abs_sub (net.centeredRoute P l k (net.D l t ω) ω)
      (net.centeredRoute P l k (net.D l 0 ω) ω)]
  have hsumR : |∑ l : Fin K, (net.centeredRoute P l k (net.D l t ω) ω -
      net.centeredRoute P l k (net.D l 0 ω) ω)| ≤
      ∑ l : Fin K, ((net.S l L ω : ℝ) + net.routingMatrix P l k * (net.S l L ω : ℝ) +
        |net.centeredRoute P l k (net.D l 0 ω) ω|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ hcR l)
  have hsumD : |∑ l : Fin K, net.routingMatrix P l k *
      (net.centeredDep P l t ω - net.centeredDep P l 0 ω)| ≤
      ∑ l : Fin K, net.routingMatrix P l k *
        ((net.S l L ω : ℝ) + net.servRate P l * (L : ℝ) + |net.centeredDep P l 0 ω|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
      rw [abs_mul, abs_of_nonneg (hP_nn l)]; exact mul_le_mul_of_nonneg_left (hcD l) (hP_nn l))
  dsimp only
  rw [netInputIncrement_zero_expand]
  linarith [hcD k,
    abs_sub ((net.centeredArr P k t ω - net.centeredArr P k 0 ω) +
      ∑ l : Fin K, (net.centeredRoute P l k (net.D l t ω) ω -
        net.centeredRoute P l k (net.D l 0 ω) ω) +
      ∑ l : Fin K, net.routingMatrix P l k *
        (net.centeredDep P l t ω - net.centeredDep P l 0 ω))
      (net.centeredDep P k t ω - net.centeredDep P k 0 ω),
    abs_add_le ((net.centeredArr P k t ω - net.centeredArr P k 0 ω) +
      ∑ l : Fin K, (net.centeredRoute P l k (net.D l t ω) ω -
        net.centeredRoute P l k (net.D l 0 ω) ω))
      (∑ l : Fin K, net.routingMatrix P l k *
        (net.centeredDep P l t ω - net.centeredDep P l 0 ω)),
    abs_add_le (net.centeredArr P k t ω - net.centeredArr P k 0 ω)
      (∑ l : Fin K, (net.centeredRoute P l k (net.D l t ω) ω -
        net.centeredRoute P l k (net.D l 0 ω) ω))]

private lemma abs_netInputIncrement_zero_le_oscillation [NeZero K] {L u : ℝ≥0}
    (hu : u ≤ L) (ω : Ω) (k : Fin K) :
    |net.netInputIncrement P 0 u ω k| ≤ net.oscillation P L ω :=
  (le_ciSup (hnet.bddAbove_abs_netInputIncrement L ω k) ⟨u, ⟨zero_le, hu⟩⟩).trans
    (Finset.le_sup'
      (fun j : Fin K ↦ ⨆ t : Set.Icc (0 : ℝ≥0) L, |net.netInputIncrement P 0 t.1 ω j|)
      (Finset.mem_univ k))

private lemma oscillation_nonneg [NeZero K] (L : ℝ≥0) (ω : Ω) :
    0 ≤ net.oscillation P L ω := by
  obtain ⟨k₀⟩ := (inferInstance : Nonempty (Fin K))
  exact (abs_nonneg _).trans (hnet.abs_netInputIncrement_zero_le_oscillation zero_le ω k₀)

private lemma lyapWeight_nonneg [NeZero K] (t : ℝ≥0) (ω : Ω) :
    0 ≤ net.lyapWeight P t ω := by
  obtain ⟨k₀⟩ := (inferInstance : Nonempty (Fin K))
  exact (div_nonneg ((Nat.cast_nonneg _).trans (hnet.Q_le_hatQ t ω k₀))
    (hnet.isSubstochasticRouting.jacksonWeights_pos k₀).le).trans
    (Finset.le_sup' (fun j ↦ net.hatQ P t ω j / (net.routingMatrix P).jacksonWeights j)
      (Finset.mem_univ k₀))

private lemma bddAbove_lyapWeight [NeZero K] (L : ℝ≥0) (ω : Ω) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) L ↦ net.lyapWeight P t.1 ω) := by
  have hP := hnet.isSubstochasticRouting
  let B : Fin K → ℝ := fun j ↦
    (net.Q j 0 ω : ℝ) + (net.A j L ω : ℝ) + ∑ l : Fin K, (net.S l L ω : ℝ)
  refine ⟨Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦
    ((net.routingMatrix P).jacksonResolv *ᵥ B) k / (net.routingMatrix P).jacksonWeights k, ?_⟩
  rintro _ ⟨⟨t, _, htL⟩, rfl⟩
  dsimp only
  rw [GeneralizedJacksonNetwork.lyapWeight_def]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hQ_le : ∀ j, net.QVec t ω j ≤ B j := fun j ↦ by
    have hnat : (net.Q j t ω : ℝ) + (net.D j t ω : ℝ) = (net.Q j 0 ω : ℝ) + (net.A j t ω : ℝ) +
        ∑ l : Fin K, (net.Phi l j (net.D l t ω) ω : ℝ) := by
      exact_mod_cast hnet.conservation j t ω
    have hA : (net.A j t ω : ℝ) ≤ (net.A j L ω : ℝ) := by
      exact_mod_cast monotone_renewalCountNat (net.arrGap j) ω htL
    have hPhi : ∀ l, (net.Phi l j (net.D l t ω) ω : ℝ) ≤ (net.S l L ω : ℝ) := fun l ↦ by
      exact_mod_cast (net.Phi_le l j _ ω).trans (monotone_renewalCountNat (net.servGap l) ω
        ((net.busyTime_le (hnet.Q_path_measurable l ω) t).trans htL))
    have hd : (0 : ℝ) ≤ (net.D j t ω : ℝ) := Nat.cast_nonneg _
    change (net.Q j t ω : ℝ) ≤ (net.Q j 0 ω : ℝ) + (net.A j L ω : ℝ) +
      ∑ l : Fin K, (net.S l L ω : ℝ)
    linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hPhi l]
  have hhat_le : net.hatQ P t ω k ≤ ((net.routingMatrix P).jacksonResolv *ᵥ B) k := by
    simp only [GeneralizedJacksonNetwork.hatQ_def, Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hQ_le j) (hP.jacksonResolv_nonneg k j)
  exact (div_le_div_of_nonneg_right hhat_le (hP.jacksonWeights_pos k).le).trans
    (Finset.le_sup' (fun j : Fin K ↦ ((net.routingMatrix P).jacksonResolv *ᵥ B) j /
      (net.routingMatrix P).jacksonWeights j) (Finset.mem_univ k))

private lemma resolv_mulVec_div_weights_le (v : Fin K → ℝ) {B : ℝ}
    (hv : ∀ j, |v j| ≤ B) (k : Fin K) :
    (((net.routingMatrix P).jacksonResolv *ᵥ v) k) /
      (net.routingMatrix P).jacksonWeights k ≤ B := by
  have hP := hnet.isSubstochasticRouting
  rw [div_le_iff₀ (hP.jacksonWeights_pos k), Matrix.jacksonWeights_apply, mul_comm, Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hv j)) (hP.jacksonResolv_nonneg k j)

private lemma hatQ_div_weights_le_of_Q_eq_zero [NeZero K] {s : ℝ≥0} {ω : Ω} {k : Fin K}
    (hQ0 : net.Q k s ω = 0) :
    net.hatQ P s ω k / (net.routingMatrix P).jacksonWeights k ≤
      (1 - (net.routingMatrix P).jacksonSlack) * net.lyapWeight P s ω := by
  have hP := hnet.isSubstochasticRouting
  rw [div_le_iff₀ (hP.jacksonWeights_pos k)]
  have hsplit := congr_fun (hP.jacksonResolv_mulVec_eq_add (net.QVec s ω)) k
  have hQVec0 : net.QVec s ω k = 0 := by
    change (net.Q k s ω : ℝ) = 0; exact_mod_cast hQ0
  simp only [Pi.add_apply, hQVec0, zero_add] at hsplit
  have h1 : net.hatQ P s ω k ≤
      ((net.routingMatrix P)ᵀ *ᵥ (net.routingMatrix P).jacksonWeights) k *
        net.lyapWeight P s ω := by
    rw [show net.hatQ P s ω k = ((net.routingMatrix P)ᵀ *ᵥ net.hatQ P s ω) k from hsplit]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (net.hatQ_le_weights_mul_lyapWeight P (fun i ↦ hP.jacksonWeights_pos i) s ω j)
      (hP.nonneg j k)
  linarith [mul_le_mul_of_nonneg_right (hP.mulVec_jacksonWeights_le k) (hnet.lyapWeight_nonneg s ω)]

omit [IsProbabilityMeasure P] in
private lemma exists_zero_of_idleness_pos {k : Fin K} {u : ℝ≥0} {ω : Ω}
    (hu : 0 < net.idleness P k u ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ≥0, s ≤ u ∧ net.Q k s ω = 0 ∧
      net.idleness P k u ω - net.idleness P k s ω ≤ ε := by
  have hQ := hnet.Q_path_measurable k ω
  have hmu := hnet.servRate_pos k
  let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (u : ℝ) | net.Q k t.toNNReal ω = 0}
  have hA_meas : MeasurableSet A := measurableSet_Icc.inter
    ((hQ.comp continuous_real_toNNReal.measurable) (measurableSet_singleton 0))
  have hidle_vol : ∀ {a b : ℝ≥0}, a ≤ b → b ≤ u →
      net.idleness P k b ω - net.idleness P k a ω =
        net.servRate P k * (volume (A ∩ Set.Ioc (a : ℝ) (b : ℝ))).toReal := fun {a b} hab hbu ↦ by
    rw [net.idleness_sub_eq_integral P hQ a b,
      intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
    congr 1
    have hcongr : ∫ t in Set.Ioc (a : ℝ) (b : ℝ),
        (if net.Q k t.toNNReal ω = 0 then (1 : ℝ) else 0) =
        ∫ t in Set.Ioc (a : ℝ) (b : ℝ), A.indicator (fun _ ↦ (1 : ℝ)) t :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        have ht_icc : t ∈ Set.Icc (0 : ℝ) (u : ℝ) :=
          ⟨a.2.trans ht.1.le, ht.2.trans (NNReal.coe_le_coe.mpr hbu)⟩
        by_cases h0 : net.Q k t.toNNReal ω = 0
        · simp [h0, Set.indicator_of_mem (show t ∈ A from ⟨ht_icc, h0⟩)]
        · simp [h0, Set.indicator_of_notMem (show t ∉ A from fun h ↦ h0 h.2)]
    rw [hcongr, setIntegral_indicator hA_meas, Set.inter_comm,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hvolA_pos : 0 < volume A := by
    by_contra h0
    have hsub0 : volume (A ∩ Set.Ioc (0 : ℝ) (u : ℝ)) = 0 :=
      measure_mono_null Set.inter_subset_left (nonpos_iff_eq_zero.mp (not_lt.mp h0))
    have hid := hidle_vol zero_le le_rfl
    rw [net.idleness_zero, sub_zero, NNReal.coe_zero, hsub0, ENNReal.toReal_zero, mul_zero] at hid
    linarith
  let S : Set ℝ := {r ∈ Set.Icc (0 : ℝ) (u : ℝ) | 0 < volume (A ∩ Set.Icc r (u : ℝ))}
  have h0S : (0 : ℝ) ∈ S :=
    ⟨⟨le_rfl, u.2⟩, by rwa [Set.inter_eq_left.mpr fun t (ht : t ∈ A) ↦ ht.1]⟩
  have hS_bdd : BddAbove S := ⟨(u : ℝ), fun _ hr ↦ hr.1.2⟩
  let τ : ℝ := sSup S
  have hτ_nn : 0 ≤ τ := le_csSup hS_bdd h0S
  have hIoi_zero : volume (A ∩ Set.Ioi τ) = 0 := by
    have hsub : A ∩ Set.Ioi τ ⊆ ⋃ n : ℕ, (A ∩ Set.Icc (τ + 1 / (n + 1 : ℝ)) (u : ℝ)) := by
      intro t ⟨htA, htτ⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr htτ)
      exact Set.mem_iUnion.mpr ⟨n, htA, by linarith, htA.1.2⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
    let r : ℝ := τ + 1 / (n + 1 : ℝ)
    have hr_gt : τ < r := by
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    by_cases hru : r ≤ (u : ℝ)
    · exact nonpos_iff_eq_zero.mp (not_lt.mp fun hpos ↦
        not_lt_of_ge (le_csSup hS_bdd ⟨⟨by linarith, hru⟩, hpos⟩) hr_gt)
    · rw [Set.Icc_eq_empty (not_le.mpr (not_le.mp hru)), Set.inter_empty, measure_empty]
  let δ : ℝ := ε / net.servRate P k
  have hδ_pos : 0 < δ := div_pos hε hmu
  obtain ⟨r, hrS, hr_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (show τ - δ < τ by linarith)
  have hpos_left : 0 < volume (A ∩ Set.Icc r τ) := by
    have hcov : A ∩ Set.Icc r (u : ℝ) ⊆ (A ∩ Set.Icc r τ) ∪ (A ∩ Set.Ioi τ) := fun t ⟨hA, hrt, _⟩ ↦
      (le_or_gt t τ).elim (fun h ↦ Or.inl ⟨hA, hrt, h⟩) (fun h ↦ Or.inr ⟨hA, h⟩)
    have hle := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
    rw [hIoi_zero, add_zero] at hle; exact lt_of_lt_of_le hrS.2 hle
  obtain ⟨s, hsA, hsr, hsτ⟩ : (A ∩ Set.Icc r τ).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hpos_left
  let s₀ : ℝ≥0 := s.toNNReal
  have hs₀_coe : (s₀ : ℝ) = s := Real.coe_toNNReal s hsA.1.1
  have hs₀_le : s₀ ≤ u := by rw [← NNReal.coe_le_coe, hs₀_coe]; exact hsA.1.2
  refine ⟨s₀, hs₀_le, hsA.2, ?_⟩
  rw [hidle_vol hs₀_le le_rfl, hs₀_coe]
  have hvol_le : volume (A ∩ Set.Ioc s (u : ℝ)) ≤ ENNReal.ofReal (τ - s) := by
    have hcov : A ∩ Set.Ioc s (u : ℝ) ⊆ Set.Ioc s τ ∪ (A ∩ Set.Ioi τ) := fun t ⟨hA, hst, _⟩ ↦
      (le_or_gt t τ).elim (fun h ↦ Or.inl ⟨hst, h⟩) (fun h ↦ Or.inr ⟨hA, h⟩)
    have hle := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
    rwa [hIoi_zero, add_zero, Real.volume_Ioc] at hle
  have htoReal_le : (volume (A ∩ Set.Ioc s (u : ℝ))).toReal ≤ τ - s :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr hsτ))
  calc net.servRate P k * (volume (A ∩ Set.Ioc s (u : ℝ))).toReal
      ≤ net.servRate P k * δ := mul_le_mul_of_nonneg_left (by linarith) hmu.le
    _ = ε := mul_div_cancel₀ ε hmu.ne'

/-- Horizon Lyapunov contraction bound for stationary subcritical generalised Jackson networks:
for every sample path `ω`, horizon `L : ℝ≥0`, and uniform drift lower bound `c` satisfying
`c ≤ \hat{\nu}_k / w_k` for all `k`, the $w$-weighted Lyapunov norm $W(L)$ satisfies
$W(L) \le \max(W(0) - c L + E(L),\; (1 - \delta) W(0) + (3/\delta) E(L))$. -/
theorem lyapWeight_le_of_horizon [NeZero K] (ω : Ω) (L : ℝ≥0) {c : ℝ}
    (hc : ∀ k, c ≤ jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k /
      (net.routingMatrix P).jacksonWeights k) :
    net.lyapWeight P L ω ≤
      max (net.lyapWeight P 0 ω - c * (L : ℝ) + net.oscillation P L ω)
        ((1 - (net.routingMatrix P).jacksonSlack) * net.lyapWeight P 0 ω +
          (3 / (net.routingMatrix P).jacksonSlack) * net.oscillation P L ω) := by
  have hP := hnet.isSubstochasticRouting
  set δ : ℝ := (net.routingMatrix P).jacksonSlack
  have hδ_pos : 0 < δ := hP.jacksonSlack_pos
  have hδ_le1 : δ ≤ 1 := hP.jacksonSlack_le_one
  have hE_nn : 0 ≤ net.oscillation P L ω := hnet.oscillation_nonneg L ω
  have hW0_nn : 0 ≤ net.lyapWeight P 0 ω := hnet.lyapWeight_nonneg 0 ω
  let M : ℝ := ⨆ t : Set.Icc (0 : ℝ≥0) L, net.lyapWeight P t.1 ω
  have hW_bdd := hnet.bddAbove_lyapWeight L ω
  have hid_nonneg : ∀ (u : ℝ≥0) (k : Fin K), 0 ≤ net.idleness P k u ω := fun u k ↦ by
    rw [← net.idleness_zero P k ω]
    exact net.idleness_mono P (hnet.servRate_pos k).le (hnet.Q_path_measurable k ω) zero_le
  have hstep_pos : ∀ {u : ℝ≥0} (hu : u ≤ L) (k : Fin K), 0 < net.idleness P k u ω →
      net.hatQ P u ω k / (net.routingMatrix P).jacksonWeights k ≤
        (1 - δ) * M + 2 * net.oscillation P L ω := fun {u} hu k hid ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hw_pos := hP.jacksonWeights_pos k
    obtain ⟨s, hsu, hQs0, hids⟩ := hnet.exists_zero_of_idleness_pos hid (mul_pos hε hw_pos)
    have hEq := congr_fun (hnet.hatQ_sub_hatQ_eq s u ω) k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hEq
    have hdrift_nn : 0 ≤ ((u : ℝ) - (s : ℝ)) *
        jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k :=
      mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsu)) (hnet.effectiveDrift_pos k).le
    have hhat_le : net.hatQ P u ω k ≤ net.hatQ P s ω k +
        ((net.routingMatrix P).jacksonResolv *ᵥ net.netInputIncrement P s u ω) k +
        (net.idleness P k u ω - net.idleness P k s ω) := by linarith
    have hxi_bd : ∀ j, |net.netInputIncrement P s u ω j| ≤ 2 * net.oscillation P L ω := fun j ↦ by
      rw [net.netInputIncrement_sub_zero]
      linarith [hnet.abs_netInputIncrement_zero_le_oscillation hu ω j,
        hnet.abs_netInputIncrement_zero_le_oscillation (hsu.trans hu) ω j,
        abs_sub (net.netInputIncrement P 0 u ω j) (net.netInputIncrement P 0 s ω j)]
    have hres_le := hnet.resolv_mulVec_div_weights_le (net.netInputIncrement P s u ω) hxi_bd k
    have hQs_le := hnet.hatQ_div_weights_le_of_Q_eq_zero hQs0
    have hWs_le : net.lyapWeight P s ω ≤ M := le_ciSup hW_bdd ⟨s, ⟨zero_le, hsu.trans hu⟩⟩
    have hdiv := div_le_div_of_nonneg_right hhat_le hw_pos.le
    simp only [add_div] at hdiv
    linarith [(div_le_iff₀ hw_pos).mpr hids,
      mul_le_mul_of_nonneg_left hWs_le (sub_nonneg.mpr hδ_le1)]
  have hstep_zero : ∀ {u : ℝ≥0} (hu : u ≤ L) (k : Fin K), 0 = net.idleness P k u ω →
      net.hatQ P u ω k / (net.routingMatrix P).jacksonWeights k ≤
        net.lyapWeight P 0 ω -
          ((u : ℝ) *
            jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k) /
            (net.routingMatrix P).jacksonWeights k +
          net.oscillation P L ω := fun {u} hu k hid0 ↦ by
    have hEq := congr_fun (hnet.hatQ_sub_hatQ_eq 0 u ω) k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_zero,
      sub_zero, net.idleness_zero, ← hid0] at hEq
    have hhat_eq : net.hatQ P u ω k = net.hatQ P 0 ω k +
        ((net.routingMatrix P).jacksonResolv *ᵥ net.netInputIncrement P 0 u ω) k -
        (u : ℝ) *
          jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k := by
      linarith
    have hres_le := hnet.resolv_mulVec_div_weights_le (net.netInputIncrement P 0 u ω)
      (fun j ↦ hnet.abs_netInputIncrement_zero_le_oscillation hu ω j) k
    have hW0_ge : net.hatQ P 0 ω k / (net.routingMatrix P).jacksonWeights k ≤
        net.lyapWeight P 0 ω :=
      Finset.le_sup' (fun j ↦ net.hatQ P 0 ω j / (net.routingMatrix P).jacksonWeights j)
        (Finset.mem_univ k)
    rw [hhat_eq, sub_div, add_div]; linarith
  have hM_le_self : M ≤ max (net.lyapWeight P 0 ω + net.oscillation P L ω)
      ((1 - δ) * M + 2 * net.oscillation P L ω) := by
    have : Nonempty (Set.Icc (0 : ℝ≥0) L) := ⟨⟨0, ⟨le_rfl, zero_le⟩⟩⟩
    refine ciSup_le fun ⟨u, _, huL⟩ ↦ Finset.sup'_le _ _ fun k _ ↦ ?_
    rcases (hid_nonneg u k).eq_or_lt with hid0 | hid_pos
    · have hdrift_nn : 0 ≤ ((u : ℝ) *
          jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k) /
          (net.routingMatrix P).jacksonWeights k :=
        div_nonneg (mul_nonneg u.2 (hnet.effectiveDrift_pos k).le) (hP.jacksonWeights_pos k).le
      exact (show net.hatQ P u ω k / (net.routingMatrix P).jacksonWeights k ≤
        net.lyapWeight P 0 ω + net.oscillation P L ω by
          linarith [hstep_zero huL k hid0]).trans (le_max_left _ _)
    · exact (hstep_pos huL k hid_pos).trans (le_max_right _ _)
  have hM_bound : M ≤ max (net.lyapWeight P 0 ω + net.oscillation P L ω)
      ((2 / δ) * net.oscillation P L ω) :=
    (le_max_iff.mp hM_le_self).elim (fun h1 ↦ h1.trans (le_max_left _ _)) fun h2 ↦
      (show M ≤ (2 / δ) * net.oscillation P L ω by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]; linarith).trans (le_max_right _ _)
  rw [GeneralizedJacksonNetwork.lyapWeight_def]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  rcases (hid_nonneg L k).eq_or_lt with hid0 | hid_pos
  · have hdrift_ge : c * (L : ℝ) ≤
        ((L : ℝ) * jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k) /
          (net.routingMatrix P).jacksonWeights k := by
      rw [mul_div_assoc, mul_comm (L : ℝ)]; exact mul_le_mul_of_nonneg_right (hc k) L.2
    exact (show net.hatQ P L ω k / (net.routingMatrix P).jacksonWeights k ≤
      net.lyapWeight P 0 ω - c * (L : ℝ) + net.oscillation P L ω by
        linarith [hstep_zero le_rfl k hid0]).trans (le_max_left _ _)
  · have h2 : (1 - δ) * M + 2 * net.oscillation P L ω ≤
        (1 - δ) * net.lyapWeight P 0 ω + (3 / δ) * net.oscillation P L ω := by
      rcases le_max_iff.mp hM_bound with hMa | hMb
      · have hmul := mul_le_mul_of_nonneg_left hMa (sub_nonneg.mpr hδ_le1)
        have h3 : 3 - δ ≤ 3 / δ := by rw [le_div_iff₀ hδ_pos]; nlinarith
        linarith [mul_le_mul_of_nonneg_right h3 hE_nn]
      · have hmul := mul_le_mul_of_nonneg_left hMb (sub_nonneg.mpr hδ_le1)
        have hsimp : (1 - δ) * ((2 / δ) * net.oscillation P L ω) + 2 * net.oscillation P L ω =
            (2 / δ) * net.oscillation P L ω := by field_simp [hδ_pos.ne']; ring
        have h23 : (2 / δ) * net.oscillation P L ω ≤ (3 / δ) * net.oscillation P L ω := by
          gcongr; norm_num
        linarith [mul_nonneg (sub_nonneg.mpr hδ_le1) hW0_nn]
    exact ((hstep_pos le_rfl k hid_pos).trans h2).trans (le_max_right _ _)

end IsStationarySubcriticalGJN

end LyapunovContraction

section GeometricTelescoping

namespace IsStationarySubcriticalGJN

variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {net : GeneralizedJacksonNetwork K Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (hnet : IsStationarySubcriticalGJN net P)

include hnet

omit [IsProbabilityMeasure P] in
private lemma lyapWeight_identDistrib [NeZero K] (t : ℝ≥0) :
    IdentDistrib (net.lyapWeight P t) (net.lyapWeight P 0) P P := by
  let F : (Fin K → ℕ) → ℝ := fun q ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦
      ((net.routingMatrix P).jacksonResolv *ᵥ fun j ↦ (q j : ℝ)) k /
        (net.routingMatrix P).jacksonWeights k
  have hF : Measurable F := measurable_of_countable F
  exact (hnet.Q_stationary t).comp hF

omit [IsProbabilityMeasure P] in
private lemma lyapWeight_measurable [NeZero K] (t : ℝ≥0) :
    Measurable (net.lyapWeight P t) := by
  let F : (Fin K → ℕ) → ℝ := fun q ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦
      ((net.routingMatrix P).jacksonResolv *ᵥ fun j ↦ (q j : ℝ)) k /
        (net.routingMatrix P).jacksonWeights k
  have hQ_meas : Measurable fun ω (k : Fin K) ↦ net.Q k t ω :=
    measurable_pi_iff.mpr fun k ↦ hnet.Q_rv_measurable k t
  exact (measurable_of_countable F).comp hQ_meas

private lemma measureReal_lyapWeight_step [NeZero K] {c y' : ℝ}
    (hc_pos : 0 < c)
    (hc : ∀ k, c ≤ jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k /
      (net.routingMatrix P).jacksonWeights k)
    (hy' : 0 < y') :
    P.real {ω | y' ≤ net.lyapWeight P 0 ω} ≤
      P.real {ω | (1 + (net.routingMatrix P).jacksonSlack / 2) * y' ≤ net.lyapWeight P 0 ω} +
        P.real {ω | ((net.routingMatrix P).jacksonSlack ^ 2 / 6) * y' ≤
          net.oscillation P (((net.routingMatrix P).jacksonSlack / c) * y').toNNReal ω} := by
  have hP := hnet.isSubstochasticRouting
  set δ : ℝ := (net.routingMatrix P).jacksonSlack
  have hδ_pos : 0 < δ := hP.jacksonSlack_pos
  have hδ_le1 : δ ≤ 1 := hP.jacksonSlack_le_one
  let L : ℝ≥0 := ((δ / c) * y').toNNReal
  have hL_coe : (L : ℝ) = (δ / c) * y' :=
    Real.coe_toNNReal _ (mul_nonneg (div_nonneg hδ_pos.le hc_pos.le) hy'.le)
  have hstat : P.real {ω | y' ≤ net.lyapWeight P 0 ω} = P.real {ω | y' ≤ net.lyapWeight P L ω} := by
    have heq := (hnet.lyapWeight_identDistrib L).measure_mem_eq (measurableSet_Ici (a := y'))
    simpa only [measureReal_def, Set.preimage, Set.mem_Ici] using congrArg ENNReal.toReal heq.symm
  rw [hstat]
  have hsub : {ω | y' ≤ net.lyapWeight P L ω} ⊆
      {ω | (1 + δ / 2) * y' ≤ net.lyapWeight P 0 ω} ∪
        {ω | (δ ^ 2 / 6) * y' ≤ net.oscillation P L ω} := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hW0_lt, hE_lt⟩
    simp only [Set.mem_ofPred_eq, not_le] at hW0_lt hE_lt
    have hbound := hnet.lyapWeight_le_of_horizon ω L hc
    have h1 : net.lyapWeight P 0 ω - c * (L : ℝ) + net.oscillation P L ω < y' := by
      have hcL : c * (L : ℝ) = δ * y' := by
        rw [hL_coe]; field_simp [hc_pos.ne']
      have hδ2 : δ ^ 2 / 6 < δ / 2 := by nlinarith
      nlinarith
    have h2 : (1 - δ) * net.lyapWeight P 0 ω + (3 / δ) * net.oscillation P L ω < y' := by
      have h2a : (1 - δ) * net.lyapWeight P 0 ω ≤ (1 - δ) * ((1 + δ / 2) * y') :=
        mul_le_mul_of_nonneg_left hW0_lt.le (sub_nonneg.mpr hδ_le1)
      have h2b : (3 / δ) * net.oscillation P L ω < (3 / δ) * ((δ ^ 2 / 6) * y') :=
        mul_lt_mul_of_pos_left hE_lt (div_pos (by norm_num) hδ_pos)
      have h2c : (3 / δ) * ((δ ^ 2 / 6) * y') = (δ / 2) * y' := by
        field_simp [hδ_pos.ne']; ring
      have h2d : (1 - δ) * ((1 + δ / 2) * y') + (δ / 2) * y' = (1 - δ ^ 2 / 2) * y' := by ring
      nlinarith [sq_pos_of_pos hδ_pos]
    have hmax : max (net.lyapWeight P 0 ω - c * (L : ℝ) + net.oscillation P L ω)
        ((1 - δ) * net.lyapWeight P 0 ω + (3 / δ) * net.oscillation P L ω) < y' :=
      max_lt h1 h2
    linarith [hω.trans hbound]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Stationary geometric telescoping bound on the tail of $W(0)$: given a positive uniform drift
lower bound `c` and a summable majorant `b` on the oscillation tails at geometrically increasing
thresholds $(1 + \delta/2)^m y$, we have $\mathbf{P}(W(0) \ge y) \le \sum_{m=0}^\infty b_m$. -/
theorem measureReal_lyapWeight_ge_le_tsum_oscillation [NeZero K] {c y : ℝ}
    (hc_pos : 0 < c)
    (hc : ∀ k, c ≤ jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) k /
      (net.routingMatrix P).jacksonWeights k)
    (hy : 0 < y) {b : ℕ → ℝ} (hb_sum : Summable b)
    (hb : ∀ m : ℕ, P.real {ω | ((net.routingMatrix P).jacksonSlack ^ 2 / 6) *
        (1 + (net.routingMatrix P).jacksonSlack / 2) ^ m * y ≤
        net.oscillation P (((net.routingMatrix P).jacksonSlack / c) *
          (1 + (net.routingMatrix P).jacksonSlack / 2) ^ m * y).toNNReal ω} ≤ b m) :
    P.real {ω | y ≤ net.lyapWeight P 0 ω} ≤ ∑' m : ℕ, b m := by
  set δ : ℝ := (net.routingMatrix P).jacksonSlack
  set ρ : ℝ := 1 + δ / 2
  have hδ_pos : 0 < δ := hnet.isSubstochasticRouting.jacksonSlack_pos
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := by linarith
  have htel : ∀ N : ℕ, P.real {ω | y ≤ net.lyapWeight P 0 ω} ≤
      P.real {ω | ρ ^ N * y ≤ net.lyapWeight P 0 ω} + ∑ m ∈ Finset.range N, b m := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hyN : 0 < ρ ^ N * y := mul_pos (pow_pos hρ_pos N) hy
      have hstep := hnet.measureReal_lyapWeight_step hc_pos hc hyN
      have hpow : ρ * (ρ ^ N * y) = ρ ^ (N + 1) * y := by rw [pow_succ']; ring
      have hosc : P.real {ω | (δ ^ 2 / 6) * (ρ ^ N * y) ≤
          net.oscillation P ((δ / c) * (ρ ^ N * y)).toNNReal ω} ≤ b N := by
        have h1 : (δ ^ 2 / 6) * (ρ ^ N * y) = (δ ^ 2 / 6) * ρ ^ N * y := by ring
        have h2 : (δ / c) * (ρ ^ N * y) = (δ / c) * ρ ^ N * y := by ring
        rw [h1, h2]
        exact hb N
      rw [hpow] at hstep
      rw [Finset.sum_range_succ]
      linarith
  have htend_tail : Tendsto (fun N : ℕ ↦ P.real {ω | ρ ^ N * y ≤ net.lyapWeight P 0 ω})
      atTop (𝓝 0) := by
    have hpow_top : Tendsto (fun N : ℕ ↦ ρ ^ N * y) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hρ_gt1).atTop_mul_const hy
    have hinter : (⋂ N : ℕ, {ω | ρ ^ N * y ≤ net.lyapWeight P 0 ω}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hpow_top (net.lyapWeight P 0 ω + 1)).exists
      exact ⟨N, by linarith⟩
    have hmeas : ∀ N : ℕ, NullMeasurableSet {ω | ρ ^ N * y ≤ net.lyapWeight P 0 ω} P := fun N ↦
      (measurableSet_le measurable_const (hnet.lyapWeight_measurable 0)).nullMeasurableSet
    have hanti : Antitone fun N : ℕ ↦ {ω | ρ ^ N * y ≤ net.lyapWeight P 0 ω} := by
      intro m n hmn ω hω
      have hle : ρ ^ m * y ≤ ρ ^ n * y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ_gt1.le hmn) hy.le
      exact hle.trans hω
    have hlim_enn : Tendsto (fun N : ℕ ↦ P {ω | ρ ^ N * y ≤ net.lyapWeight P 0 ω})
        atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top P _⟩
      rw [hinter, measure_empty] at h
      exact h
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_enn
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using hcomp
  have htend_rhs : Tendsto (fun N : ℕ ↦
      P.real {ω | ρ ^ N * y ≤ net.lyapWeight P 0 ω} + ∑ m ∈ Finset.range N, b m)
      atTop (𝓝 (0 + ∑' m : ℕ, b m)) :=
    htend_tail.add hb_sum.hasSum.tendsto_sum_nat
  rw [zero_add] at htend_rhs
  exact ge_of_tendsto' htend_rhs htel

/-- Stationary geometric telescoping bound on the queue-length tail $\mathbf{P}(Q_k(0) \ge x)$
for `x > 0`, obtained from `measureReal_lyapWeight_ge_le_tsum_oscillation` at $y = \delta x$ via
`Q_le_inv_slack_mul_lyapWeight`. -/
theorem measureReal_Q_ge_le_tsum_oscillation [NeZero K] (k : Fin K) {c x : ℝ}
    (hc_pos : 0 < c)
    (hc : ∀ j, c ≤ jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) j /
      (net.routingMatrix P).jacksonWeights j)
    (hx : 0 < x) {b : ℕ → ℝ} (hb_sum : Summable b)
    (hb : ∀ m : ℕ, P.real {ω | ((net.routingMatrix P).jacksonSlack ^ 2 / 6) *
        (1 + (net.routingMatrix P).jacksonSlack / 2) ^ m *
        ((net.routingMatrix P).jacksonSlack * x) ≤
        net.oscillation P (((net.routingMatrix P).jacksonSlack / c) *
          (1 + (net.routingMatrix P).jacksonSlack / 2) ^ m *
          ((net.routingMatrix P).jacksonSlack * x)).toNNReal ω} ≤ b m) :
    P.real {ω | x ≤ (net.Q k 0 ω : ℝ)} ≤ ∑' m : ℕ, b m := by
  have hδ_pos : 0 < (net.routingMatrix P).jacksonSlack :=
    hnet.isSubstochasticRouting.jacksonSlack_pos
  have hsub : {ω | x ≤ (net.Q k 0 ω : ℝ)} ⊆
      {ω | (net.routingMatrix P).jacksonSlack * x ≤ net.lyapWeight P 0 ω} := by
    intro ω hω
    have hq := hnet.Q_le_inv_slack_mul_lyapWeight 0 ω k
    calc (net.routingMatrix P).jacksonSlack * x
        ≤ (net.routingMatrix P).jacksonSlack * (net.Q k 0 ω : ℝ) :=
          mul_le_mul_of_nonneg_left hω hδ_pos.le
      _ ≤ (net.routingMatrix P).jacksonSlack *
            ((net.routingMatrix P).jacksonSlack⁻¹ * net.lyapWeight P 0 ω) :=
          mul_le_mul_of_nonneg_left hq hδ_pos.le
      _ = net.lyapWeight P 0 ω := by
          rw [← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul]
  exact (measureReal_mono hsub).trans
    (hnet.measureReal_lyapWeight_ge_le_tsum_oscillation hc_pos hc (mul_pos hδ_pos hx) hb_sum hb)

end IsStationarySubcriticalGJN

end GeometricTelescoping

section BusyTimeOccupation

private lemma ofReal_sub_eq_coe_tsub (u x₀ : ℝ≥0) :
    ENNReal.ofReal ((u : ℝ) - (x₀ : ℝ)) = ((u - x₀ : ℝ≥0) : ℝ≥0∞) := by
  by_cases hxu : x₀ ≤ u
  · rw [← NNReal.coe_sub hxu, ENNReal.ofReal_coe_nnreal]
  · have hlt : (u : ℝ) < (x₀ : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_not_ge hxu)
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith), tsub_eq_zero_of_le (le_of_not_ge hxu),
      ENNReal.coe_zero]

namespace IsStationarySubcriticalGJN

variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {net : GeneralizedJacksonNetwork K Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (hnet : IsStationarySubcriticalGJN net P)

include hnet

omit [IsProbabilityMeasure P] in
private lemma volume_busy_residual_le (l : Fin K) (T : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) {ω : Ω}
    (hlim : Tendsto (fun n ↦ arrival (net.servGap l) n ω) atTop atTop) :
    volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧
        0 < net.Q l t.toNNReal ω ∧ x < (net.V l t.toNNReal ω : ℝ)} ≤
      min (T : ℝ≥0∞) (net.servGap l 0 ω : ℝ≥0∞) +
        ∑' m : ℕ, if arrival (fun j ↦ net.servGap l (j + 1)) m ω ≤ T then
          ((net.servGap l (m + 1) ω - x.toNNReal : ℝ≥0) : ℝ≥0∞) else 0 := by
  let x₀ : ℝ≥0 := x.toNNReal
  have hx₀_coe : (x₀ : ℝ) = x := Real.coe_toNNReal x hx
  let Z : ℕ → Ω → ℝ≥0 := fun j ω ↦ net.servGap l (j + 1) ω
  let E : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧
    0 < net.Q l t.toNNReal ω ∧ x < (net.V l t.toNNReal ω : ℝ)}
  let En : ℕ → Set ℝ := fun n ↦ {t ∈ E | net.D l t.toNNReal ω = n}
  have hQ := hnet.Q_path_measurable l ω
  have hH_meas : MeasurableSet {t : ℝ | 0 < net.Q l t.toNNReal ω} :=
    measurableSet_lt measurable_const (hQ.comp continuous_real_toNNReal.measurable)
  have hEn_bound : ∀ n : ℕ,
      volume (En n) ≤ ((net.servGap l n ω - x₀ : ℝ≥0) : ℝ≥0∞) := fun n ↦ by
    by_cases hne : (En n).Nonempty
    · have hbddB : BddBelow (En n) := ⟨0, fun t ht ↦ ht.1.1.1⟩
      have hbddA : BddAbove (En n) := ⟨(T : ℝ), fun t ht ↦ ht.1.1.2⟩
      let a : ℝ := sInf (En n); let b : ℝ := sSup (En n)
      have ha_nn : 0 ≤ a := le_csInf hne fun t ht ↦ ht.1.1.1
      have hab : a ≤ b := by
        obtain ⟨t, ht⟩ := hne; exact (csInf_le hbddB ht).trans (le_csSup hbddA ht)
      let a₀ : ℝ≥0 := a.toNNReal; let b₀ : ℝ≥0 := b.toNNReal
      have ha₀ : (a₀ : ℝ) = a := Real.coe_toNNReal a ha_nn
      have hb₀ : (b₀ : ℝ) = b := Real.coe_toNNReal b (ha_nn.trans hab)
      have hvol_le : volume (En n) ≤
          ENNReal.ofReal ((net.busyTime l b₀ ω : ℝ) - (net.busyTime l a₀ ω : ℝ)) := by
        let H : Set ℝ := {t : ℝ | 0 < net.Q l t.toNNReal ω}
        have hsub : En n ⊆ {a} ∪ (Set.Ioc a b ∩ H) := fun t ht ↦
          (csInf_le hbddB ht).eq_or_lt.elim (fun h ↦ Or.inl h.symm)
            (fun h ↦ Or.inr ⟨⟨h, le_csSup hbddA ht⟩, ht.1.2.1⟩)
        have hv1 : volume (En n) ≤ volume (Set.Ioc a b ∩ H) := by
          simpa using (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
        have hbus_eq : (net.busyTime l b₀ ω : ℝ) - (net.busyTime l a₀ ω : ℝ) =
            (volume (Set.Ioc a b ∩ H)).toReal := by
          rw [net.coe_busyTime_sub hQ a₀ b₀, ha₀, hb₀, intervalIntegral.integral_of_le hab]
          have hcongr : ∫ t in Set.Ioc a b,
              (if 0 < net.Q l t.toNNReal ω then (1 : ℝ) else 0) =
              ∫ t in Set.Ioc a b, H.indicator (fun _ ↦ (1 : ℝ)) t :=
            setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
              by_cases h0 : 0 < net.Q l t.toNNReal ω <;> simp [H, h0]
          rw [hcongr, setIntegral_indicator hH_meas, setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def]
        have hfin : volume (Set.Ioc a b ∩ H) ≠ ∞ :=
          ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono Set.inter_subset_left)
        rwa [hbus_eq, ENNReal.ofReal_toReal hfin]
      have harr_le : (arrival (net.servGap l) n ω : ℝ) ≤ (net.busyTime l a₀ ω : ℝ) := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨t, htEn, htlt⟩ := exists_lt_of_csInf_lt hne (show a < a + ε by linarith)
        have hat : a ≤ t := csInf_le hbddB htEn
        let t₀ : ℝ≥0 := t.toNNReal
        have ht₀ : (t₀ : ℝ) = t := Real.coe_toNNReal t (ha_nn.trans hat)
        have harr_t : (arrival (net.servGap l) n ω : ℝ) ≤ (net.busyTime l t₀ ω : ℝ) := by
          have h := arrival_renewalCountNat_le hlim (net.busyTime l t₀ ω)
          rw [← GeneralizedJacksonNetwork.S_apply, ← GeneralizedJacksonNetwork.D_apply, htEn.2] at h
          exact NNReal.coe_le_coe.mpr h
        have hlip := net.busyTime_sub_le hQ
          (show a₀ ≤ t₀ by rw [← NNReal.coe_le_coe, ha₀, ht₀]; exact hat)
        rw [ha₀, ht₀] at hlip; linarith
      have hbus_le : (net.busyTime l b₀ ω : ℝ) ≤
          (arrival (net.servGap l) (n + 1) ω : ℝ) - x := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨t, htEn, htgt⟩ := exists_lt_of_lt_csSup hne (show b - ε < b by linarith)
        have htb : t ≤ b := le_csSup hbddA htEn
        let t₀ : ℝ≥0 := t.toNNReal
        have ht₀ : (t₀ : ℝ) = t := Real.coe_toNNReal t htEn.1.1.1
        have hres := hnet.residual_service_eq l t₀ ω htEn.1.2.1 hlim
        rw [htEn.2] at hres
        have hlip := net.busyTime_sub_le hQ
          (show t₀ ≤ b₀ by rw [← NNReal.coe_le_coe, ht₀, hb₀]; exact htb)
        rw [ht₀, hb₀] at hlip; linarith [htEn.1.2.2]
      have hdiff : (net.busyTime l b₀ ω : ℝ) - (net.busyTime l a₀ ω : ℝ) ≤
          (net.servGap l n ω : ℝ) - (x₀ : ℝ) := by
        have hsucc : (arrival (net.servGap l) (n + 1) ω : ℝ) =
            (arrival (net.servGap l) n ω : ℝ) + (net.servGap l n ω : ℝ) := by
          exact_mod_cast arrival_succ (net.servGap l) n ω
        rw [hx₀_coe]; linarith
      exact hvol_le.trans ((ENNReal.ofReal_le_ofReal hdiff).trans
        (le_of_eq (ofReal_sub_eq_coe_tsub (net.servGap l n ω) x₀)))
    · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]
  have hcov : E ⊆ ⋃ n : ℕ, En n := fun t ht ↦ Set.mem_iUnion.mpr ⟨net.D l t.toNNReal ω, ht, rfl⟩
  have hE0 : volume (En 0) ≤ min (T : ℝ≥0∞) (net.servGap l 0 ω : ℝ≥0∞) :=
    le_min ((measure_mono (μ := volume) (show En 0 ⊆ Set.Icc (0 : ℝ) (T : ℝ) from
      fun t ht ↦ ht.1.1)).trans_eq (by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]))
      ((hEn_bound 0).trans (ENNReal.coe_le_coe.mpr tsub_le_self))
  have hEsucc : ∀ m : ℕ, volume (En (m + 1)) ≤
      if arrival Z m ω ≤ T then ((Z m ω - x₀ : ℝ≥0) : ℝ≥0∞) else 0 := fun m ↦ by
    by_cases hne : (En (m + 1)).Nonempty
    · obtain ⟨t, htEn⟩ := hne
      let t₀ : ℝ≥0 := t.toNNReal
      have ht₀_le : t₀ ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal t htEn.1.1.1]; exact htEn.1.1.2
      have harr_m : arrival (net.servGap l) (m + 1) ω ≤ T := by
        have h1 := arrival_renewalCountNat_le hlim (net.busyTime l t₀ ω)
        rw [← GeneralizedJacksonNetwork.S_apply, ← GeneralizedJacksonNetwork.D_apply, htEn.2] at h1
        exact h1.trans ((net.busyTime_le hQ t₀).trans ht₀_le)
      have hZm : arrival Z m ω ≤ T := by
        have hsplit : arrival (net.servGap l) (m + 1) ω = arrival Z m ω + net.servGap l 0 ω := by
          simp only [arrival_def, Z, Finset.sum_range_succ']
        rw [hsplit] at harr_m; exact le_self_add.trans harr_m
      simp only [hZm, ↓reduceIte]; exact hEn_bound (m + 1)
    · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]
  calc volume E
      ≤ ∑' n : ℕ, volume (En n) := (measure_mono (μ := volume) hcov).trans (measure_iUnion_le En)
    _ = volume (En 0) + ∑' m : ℕ, volume (En (m + 1)) :=
          tsum_eq_zero_add' CompleteLattice.summable
    _ ≤ min (T : ℝ≥0∞) (net.servGap l 0 ω : ℝ≥0∞) +
          ∑' m : ℕ, if arrival Z m ω ≤ T then ((Z m ω - x₀ : ℝ≥0) : ℝ≥0∞) else 0 :=
        add_le_add hE0 (tsum_le_tsum hEsucc)

omit [IsProbabilityMeasure P] in
private lemma indepFun_arrival_servGap (l : Fin K) (m : ℕ) :
    IndepFun (arrival (fun j ↦ net.servGap l (j + 1)) m) (net.servGap l (m + 1)) P := by
  let Z : ℕ → Ω → ℝ≥0 := fun j ω ↦ net.servGap l (j + 1) ω
  have hind := (hnet.servGap_indep l).indepFun_finset (Finset.range m) {m}
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self)
    fun j ↦ hnet.servGap_meas l (j + 1)
  have hcomp := hind.comp
    (Finset.measurable_sum Finset.univ fun (j : Finset.range m) _ ↦ measurable_pi_apply j)
    (measurable_pi_apply (⟨m, Finset.mem_singleton_self m⟩ : ({m} : Finset ℕ)))
  have h1 : (fun f : Finset.range m → ℝ≥0 ↦ ∑ j : Finset.range m, f j) ∘
      (fun ω (j : Finset.range m) ↦ Z j.1 ω) = arrival Z m := by
    funext ω; simp only [Function.comp_apply, arrival_def]
    exact Finset.sum_attach (Finset.range m) (fun j ↦ Z j ω)
  rwa [h1] at hcomp

/-- Stationary busy-time occupation bound: for every station `l` and `x ≥ 0`,
$\mathbf{P}(Q_l(0) > 0,\; V_l(0) > x) \le G_{l,\mathrm{eq}}((x, \infty))$,
where $G_{l,\mathrm{eq}}$ is the equilibrium excess law of `net.servGap l 1`. -/
theorem measure_busy_residual_gt_le_equilibriumExcessLaw (l : Fin K) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | 0 < net.Q l 0 ω ∧ x < (net.V l 0 ω : ℝ)} ≤
      (P.map (net.servGap l 1)).equilibriumExcessLaw (Set.Ioi x) := by
  let x₀ : ℝ≥0 := x.toNNReal
  have hx₀_coe : (x₀ : ℝ) = x := Real.coe_toNNReal x hx
  let Z : ℕ → Ω → ℝ≥0 := fun j ω ↦ net.servGap l (j + 1) ω
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ hnet.servGap_meas l (j + 1)
  let F : Measure ℝ≥0 := P.map (net.servGap l 1)
  have hF_prob : IsProbabilityMeasure F :=
    ⟨by rw [Measure.map_apply (hnet.servGap_meas l 1) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hF0 : F {0} < 1 := by
    rw [Measure.map_apply (hnet.servGap_meas l 1) (measurableSet_singleton 0)]
    exact hnet.servGap_zero_lt_one l
  let A₀ : Set Ω := {ω | 0 < net.Q l 0 ω ∧ x < (net.V l 0 ω : ℝ)}
  have hmean_eq : ∫⁻ u, (u : ℝ≥0∞) ∂F = ENNReal.ofReal (∫ ω, (net.servGap l 1 ω : ℝ) ∂P) := by
    rw [lintegral_map measurable_coe_nnreal_ennreal (hnet.servGap_meas l 1)]
    simpa only [ENNReal.ofReal_coe_nnreal] using (ofReal_integral_eq_lintegral_ofReal
      (hnet.servGap_mean_int l) (ae_of_all _ fun ω ↦ (net.servGap l 1 ω).2)).symm
  have hmean_ne0 : ∫⁻ u, (u : ℝ≥0∞) ∂F ≠ 0 := by
    rw [hmean_eq]; exact (ENNReal.ofReal_pos.mpr (hnet.servGap_mean_pos l)).ne'
  have hmean_ne_top : ∫⁻ u, (u : ℝ≥0∞) ∂F ≠ ∞ := by rw [hmean_eq]; exact ENNReal.ofReal_ne_top
  let J : ℝ≥0∞ := ∫⁻ u, ((u - x₀ : ℝ≥0) : ℝ≥0∞) ∂F
  have hJ_ne_top : J ≠ ∞ :=
    ne_top_of_le_ne_top hmean_ne_top (lintegral_mono fun u ↦ ENNReal.coe_le_coe.mpr tsub_le_self)
  have hT_bound : ∀ T : ℝ≥0, (T : ℝ≥0∞) * P A₀ ≤
      (∫⁻ ω, min (T : ℝ≥0∞) (net.servGap l 0 ω : ℝ≥0∞) ∂P) +
        (1 + F.renewalFunction T) * J := fun T ↦ by
    let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧
      0 < net.Q l p.1.toNNReal p.2 ∧ x < (net.V l p.1.toNNReal p.2 : ℝ)}
    have hS_meas : MeasurableSet S := by
      have hf : Measurable fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2) :=
        (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
      exact (measurableSet_Icc.preimage measurable_fst).inter
        ((measurableSet_lt measurable_const ((hnet.Q_meas l).comp hf)).inter
          (measurableSet_lt measurable_const
            (measurable_coe_nnreal_real.comp ((hnet.V_meas l).comp hf))))
    have htonelli : (T : ℝ≥0∞) * P A₀ = ∫⁻ ω,
        volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧
          0 < net.Q l t.toNNReal ω ∧ x < (net.V l t.toNNReal ω : ℝ)} ∂P := by
      let μT : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))
      have hμT_fin : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Icc]⟩
      have hswap := lintegral_lintegral_swap (μ := μT) (ν := P)
        (f := fun t ω ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, ω))
        (aemeasurable_const.indicator hS_meas)
      have hlhs : ∫⁻ t, (∫⁻ ω, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, ω) ∂P) ∂μT =
          (T : ℝ≥0∞) * P A₀ := by
        have hinner : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
            ∫⁻ ω, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, ω) ∂P = P A₀ := fun t ht ↦ by
          let Bt : Set Ω := {ω | 0 < net.Q l t.toNNReal ω ∧ x < (net.V l t.toNNReal ω : ℝ)}
          have hBt_meas : MeasurableSet Bt :=
            (measurableSet_lt measurable_const (hnet.Q_rv_measurable l t.toNNReal)).inter
              (measurableSet_lt measurable_const
                (measurable_coe_nnreal_real.comp (hnet.V_rv_measurable l t.toNNReal)))
          have heq : (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, ω)) =
              Bt.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            funext ω; by_cases hω : ω ∈ Bt
            · rw [Set.indicator_of_mem (show (t, ω) ∈ S from ⟨ht, hω.1, hω.2⟩),
                Set.indicator_of_mem hω]
            · rw [Set.indicator_of_notMem (show (t, ω) ∉ S from fun h ↦ hω ⟨h.2.1, h.2.2⟩),
                Set.indicator_of_notMem hω]
          rw [heq, lintegral_indicator_const hBt_meas, one_mul]
          exact hnet.QV_stationary l t.toNNReal x
        rw [setLIntegral_congr_fun measurableSet_Icc hinner, setLIntegral_const, Real.volume_Icc,
          sub_zero, ENNReal.ofReal_coe_nnreal, mul_comm]
      have hrhs : ∫⁻ ω, (∫⁻ t, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, ω) ∂μT) ∂P =
          ∫⁻ ω, volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧
            0 < net.Q l t.toNNReal ω ∧ x < (net.V l t.toNNReal ω : ℝ)} ∂P :=
        lintegral_congr fun ω ↦ by
          let Eω : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧
            0 < net.Q l t.toNNReal ω ∧ x < (net.V l t.toNNReal ω : ℝ)}
          have hEω_meas : MeasurableSet Eω :=
            hS_meas.preimage (measurable_id.prodMk measurable_const)
          have heq : (fun t ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, ω)) =
              Eω.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            funext t; by_cases ht : t ∈ Eω
            · rw [Set.indicator_of_mem (show (t, ω) ∈ S from ht), Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem (show (t, ω) ∉ S from ht), Set.indicator_of_notMem ht]
          rw [heq, lintegral_indicator_const hEω_meas, one_mul,
            Measure.restrict_apply hEω_meas, Set.inter_eq_left.mpr fun t (ht : t ∈ Eω) ↦ ht.1]
      rw [← hlhs, hswap, hrhs]
    rw [htonelli]
    have hterm_meas : ∀ m : ℕ, Measurable fun ω ↦
        if arrival Z m ω ≤ T then ((Z m ω - x₀ : ℝ≥0) : ℝ≥0∞) else 0 := fun m ↦
      Measurable.ite (measurableSet_le (measurable_arrival hZ_meas m) measurable_const)
        (measurable_coe_nnreal_ennreal.comp ((hZ_meas m).sub measurable_const)) measurable_const
    have hsum_eq : ∫⁻ ω, (∑' m : ℕ,
        if arrival Z m ω ≤ T then ((Z m ω - x₀ : ℝ≥0) : ℝ≥0∞) else 0) ∂P =
        (1 + F.renewalFunction T) * J := by
      rw [lintegral_tsum fun m ↦ (hterm_meas m).aemeasurable]
      have heach : ∀ m : ℕ,
          (∫⁻ ω, (if arrival Z m ω ≤ T then ((Z m ω - x₀ : ℝ≥0) : ℝ≥0∞) else 0) ∂P) =
            P {ω | arrival Z m ω ≤ T} * J := fun m ↦ by
        let f : Ω → ℝ≥0∞ := fun ω ↦ if arrival Z m ω ≤ T then 1 else 0
        let g : Ω → ℝ≥0∞ := fun ω ↦ ((Z m ω - x₀ : ℝ≥0) : ℝ≥0∞)
        have hfg : (fun ω ↦ if arrival Z m ω ≤ T then ((Z m ω - x₀ : ℝ≥0) : ℝ≥0∞) else 0) =
            f * g := by funext ω; simp only [Pi.mul_apply, f, g]; split_ifs <;> simp
        have hφ : Measurable fun u : ℝ≥0 ↦ ((u - x₀ : ℝ≥0) : ℝ≥0∞) :=
          measurable_coe_nnreal_ennreal.comp (measurable_id.sub measurable_const)
        have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (f := f) (g := g)
          (Measurable.ite (measurableSet_le (measurable_arrival hZ_meas m) measurable_const)
            measurable_const measurable_const)
          (hφ.comp (hZ_meas m))
          ((hnet.indepFun_arrival_servGap l m).comp
            (Measurable.ite (measurableSet_Iic (a := T)) measurable_const measurable_const) hφ)
        rw [hfg, hprod]
        have hf_int : ∫⁻ ω, f ω ∂P = P {ω | arrival Z m ω ≤ T} := by
          have hind : f = ({ω | arrival Z m ω ≤ T}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            funext ω; by_cases h : arrival Z m ω ≤ T <;> simp [f, h]
          rw [hind, lintegral_indicator_const
            (measurableSet_le (measurable_arrival hZ_meas m) measurable_const), one_mul]
        have hg_int : ∫⁻ ω, g ω ∂P = J :=
          ((hnet.servGap_ident l m).comp hφ).lintegral_eq.trans
            (lintegral_map hφ (hnet.servGap_meas l 1)).symm
        rw [hf_int, hg_int]
      simp_rw [heach, ENNReal.tsum_mul_right]
      congr 1
      rw [tsum_eq_zero_add' CompleteLattice.summable, show P {ω | arrival Z 0 ω ≤ T} = 1 by
        simp [arrival_zero]]
      congr 1
      have hrc : ∑' m : ℕ, P {ω | arrival Z (m + 1) ω ≤ T} = ∫⁻ ω, renewalCount Z T ω ∂P := by
        have hterm : ∀ m : ℕ, P {ω | arrival Z (m + 1) ω ≤ T} =
            ∫⁻ ω, (if arrival Z (m + 1) ω ≤ T then (1 : ℝ≥0∞) else 0) ∂P := fun m ↦ by
          have hind : (fun ω ↦ if arrival Z (m + 1) ω ≤ T then (1 : ℝ≥0∞) else 0) =
              ({ω | arrival Z (m + 1) ω ≤ T}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            funext ω; by_cases h : arrival Z (m + 1) ω ≤ T <;> simp [h]
          rw [hind, lintegral_indicator_const
            (measurableSet_le (measurable_arrival hZ_meas (m + 1)) measurable_const), one_mul]
        simp_rw [hterm]
        rw [← lintegral_tsum fun m ↦
          (Measurable.ite (measurableSet_le (measurable_arrival hZ_meas (m + 1)) measurable_const)
            measurable_const measurable_const).aemeasurable]
        exact lintegral_congr fun ω ↦ (renewalCount_def Z T ω).symm
      rw [hrc, lintegral_renewalCount (hnet.servGap_indep l) (hnet.servGap_ident l) T]
    have hmin_meas : Measurable fun ω ↦ min (T : ℝ≥0∞) (net.servGap l 0 ω : ℝ≥0∞) :=
      measurable_const.min (measurable_coe_nnreal_ennreal.comp (hnet.servGap_meas l 0))
    calc ∫⁻ ω, volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧
            0 < net.Q l t.toNNReal ω ∧ x < (net.V l t.toNNReal ω : ℝ)} ∂P
        ≤ ∫⁻ ω, (min (T : ℝ≥0∞) (net.servGap l 0 ω : ℝ≥0∞) +
            ∑' m : ℕ, if arrival Z m ω ≤ T then ((Z m ω - x₀ : ℝ≥0) : ℝ≥0∞) else 0) ∂P :=
          lintegral_mono_ae <| (hnet.ae_tendsto_servGap l).mono fun ω hω ↦
            hnet.volume_busy_residual_le l T hx hω
      _ = (∫⁻ ω, min (T : ℝ≥0∞) (net.servGap l 0 ω : ℝ≥0∞) ∂P) +
            (1 + F.renewalFunction T) * J := by
          rw [lintegral_add_left hmin_meas, hsum_eq]
  have hreal_bound : ∀ n : ℕ, P.real A₀ ≤
      (∫ ω, min (1 : ℝ) ((net.servGap l 0 ω : ℝ) / ((n + 1 : ℕ) : ℝ)) ∂P) +
        ((1 + (F.renewalFunction ((n + 1 : ℕ) : ℝ≥0)).toReal) / ((n + 1 : ℕ) : ℝ)) * J.toReal :=
    fun n ↦ by
    let T : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)
    have hT_coe : (T : ℝ) = ((n + 1 : ℕ) : ℝ) := NNReal.coe_natCast (n + 1)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by rw [hT_coe]; positivity
    have hmin_fin : (∫⁻ ω, min (T : ℝ≥0∞) (net.servGap l 0 ω : ℝ≥0∞) ∂P) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := T))
        ((lintegral_mono (μ := P) fun _ ↦ min_le_left (T : ℝ≥0∞) _).trans_eq (by simp))
    have hrf_fin : F.renewalFunction T ≠ ∞ := (F.renewalFunction_lt_top hF0 T).ne
    have hterm2_fin : (1 + F.renewalFunction T) * J ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hrf_fin⟩) hJ_ne_top
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmin_fin, hterm2_fin⟩) (hT_bound T)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add hmin_fin hterm2_fin,
      ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top hrf_fin, ENNReal.toReal_one] at hto
    have hmin_eq : (∫⁻ ω, min (T : ℝ≥0∞) (net.servGap l 0 ω : ℝ≥0∞) ∂P).toReal / (T : ℝ) =
        ∫ ω, min (1 : ℝ) ((net.servGap l 0 ω : ℝ) / (T : ℝ)) ∂P := by
      have hof : (∫⁻ ω, min (T : ℝ≥0∞) (net.servGap l 0 ω : ℝ≥0∞) ∂P).toReal =
          ∫ ω, min (T : ℝ) (net.servGap l 0 ω : ℝ) ∂P := by
        have h1 := integral_eq_lintegral_of_nonneg_ae (μ := P)
          (ae_of_all P fun ω ↦ le_min T.2 (net.servGap l 0 ω).2)
          (measurable_const.min
            (measurable_coe_nnreal_real.comp (hnet.servGap_meas l 0))).aestronglyMeasurable
        refine (congrArg ENNReal.toReal (lintegral_congr fun ω ↦ ?_)).trans h1.symm
        rw [ENNReal.ofReal_min]
        exact congrArg₂ min ENNReal.ofReal_coe_nnreal.symm ENNReal.ofReal_coe_nnreal.symm
      rw [hof, ← integral_div]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only; rw [← min_div_div_right hT_pos.le, div_self hT_pos.ne'])
    have hdiv := div_le_div_of_nonneg_right hto hT_pos.le
    rw [mul_div_cancel_left₀ _ hT_pos.ne', add_div, hmin_eq, mul_div_right_comm] at hdiv
    simpa only [measureReal_def, hT_coe] using hdiv
  have hlim1 : Tendsto (fun n : ℕ ↦
      ∫ ω, min (1 : ℝ) ((net.servGap l 0 ω : ℝ) / ((n + 1 : ℕ) : ℝ)) ∂P) atTop (𝓝 0) := by
    rw [← show ∫ _ : Ω, (0 : ℝ) ∂P = 0 by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun _ ↦ (measurable_const.min ((measurable_coe_nnreal_real.comp
        (hnet.servGap_meas l 0)).div_const _)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        have hnn : 0 ≤ min (1 : ℝ) ((net.servGap l 0 ω : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
          le_min zero_le_one (div_nonneg (net.servGap l 0 ω).2 (Nat.cast_nonneg _))
        rw [Real.norm_of_nonneg hnn]
        exact min_le_left _ _)
      (ae_of_all _ fun ω ↦ by
        have hm := (tendsto_const_nhds (x := (1 : ℝ))).min
          ((tendsto_const_div_atTop_nhds_zero_nat (net.servGap l 0 ω : ℝ)).comp
            (tendsto_add_atTop_nat 1))
        simpa only [Function.comp_apply, min_eq_right zero_le_one] using hm)
  have hlim2 : Tendsto (fun n : ℕ ↦
      ((1 + (F.renewalFunction ((n + 1 : ℕ) : ℝ≥0)).toReal) / ((n + 1 : ℕ) : ℝ)) * J.toReal) atTop
      (𝓝 ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹.toReal * J.toReal)) := by
    have hsum : Tendsto (fun n : ℕ ↦
        (1 + (F.renewalFunction ((n + 1 : ℕ) : ℝ≥0)).toReal) / ((n + 1 : ℕ) : ℝ)) atTop
        (𝓝 (0 + (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹.toReal)) := by
      refine (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).add
        ((F.tendsto_renewalFunction_div hF0).comp
          (tendsto_natCast_atTop_atTop (R := ℝ≥0) |>.comp (tendsto_add_atTop_nat 1)))).congr
        fun n ↦ by simp only [Function.comp_apply, add_div, NNReal.coe_natCast]
    rw [zero_add] at hsum; exact hsum.mul_const J.toReal
  have hreal_le : P.real A₀ ≤ (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹.toReal * J.toReal :=
    ge_of_tendsto' (by simpa only [zero_add] using hlim1.add hlim2) hreal_bound
  have heq_rhs : F.equilibriumExcessLaw (Set.Ioi x) = (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ * J := by
    rw [← hx₀_coe, Measure.equilibriumExcessLaw_Ioi F x₀]
  rw [heq_rhs, ← ENNReal.toReal_le_toReal (measure_ne_top P A₀)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hmean_ne0) hJ_ne_top), ENNReal.toReal_mul]
  exact hreal_le

/-- Initial service delay tail dominance: for every station `l` and `x ≥ 0`,
$\mathbf{P}(\eta_l^{(0)} > x) \le G_l((x, \infty)) + G_{l,\mathrm{eq}}((x, \infty))$. -/
theorem measure_servGap_zero_gt_le (l : Fin K) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x < (net.servGap l 0 ω : ℝ)} ≤
      (P.map (net.servGap l 1)) {u : ℝ≥0 | x < (u : ℝ)} +
        (P.map (net.servGap l 1)).equilibriumExcessLaw (Set.Ioi x) := by
  have hsub : {ω | x < (net.servGap l 0 ω : ℝ)} ⊆
      {ω | x < (net.freshEta l ω : ℝ)} ∪ {ω | 0 < net.Q l 0 ω ∧ x < (net.V l 0 ω : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hnet.servGap_zero_eq l ω] at hω
    by_cases hq : 0 < net.Q l 0 ω <;> simp only [hq, ↓reduceIte] at hω
    · exact Or.inr ⟨hq, hω⟩
    · exact Or.inl hω
  have hfresh : P {ω | x < (net.freshEta l ω : ℝ)} =
      (P.map (net.servGap l 1)) {u : ℝ≥0 | x < (u : ℝ)} := by
    have hmeas_set : MeasurableSet {u : ℝ≥0 | x < (u : ℝ)} :=
      measurableSet_lt measurable_const measurable_coe_nnreal_real
    rw [Measure.map_apply (hnet.servGap_meas l 1) hmeas_set]
    exact (hnet.freshEta_ident l).measure_mem_eq hmeas_set
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
  rw [hfresh]
  exact add_le_add_right (hnet.measure_busy_residual_gt_le_equilibriumExcessLaw l hx) _

end IsStationarySubcriticalGJN

end BusyTimeOccupation

section OscillationDecomposition

namespace GeneralizedJacksonNetwork

variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (net : GeneralizedJacksonNetwork K Ω)
  (P : Measure Ω)

/-- Centered positive-direction interarrival increment $\lambda_k \xi_k^{(j+1)} - 1$. -/
def arrIncPos (k : Fin K) (j : ℕ) (ω : Ω) : ℝ :=
  net.arrRate P k * (net.arrGap k (j + 1) ω : ℝ) - 1

/-- Pointwise evaluation of `arrIncPos`. -/
@[simp, grind =]
lemma arrIncPos_apply (k : Fin K) (j : ℕ) (ω : Ω) :
    net.arrIncPos P k j ω = net.arrRate P k * (net.arrGap k (j + 1) ω : ℝ) - 1 := rfl

/-- Centered negative-direction interarrival increment $1 - \lambda_k \xi_k^{(j+1)}$. -/
def arrIncNeg (k : Fin K) (j : ℕ) (ω : Ω) : ℝ :=
  1 - net.arrRate P k * (net.arrGap k (j + 1) ω : ℝ)

/-- Pointwise evaluation of `arrIncNeg`. -/
@[simp, grind =]
lemma arrIncNeg_apply (k : Fin K) (j : ℕ) (ω : Ω) :
    net.arrIncNeg P k j ω = 1 - net.arrRate P k * (net.arrGap k (j + 1) ω : ℝ) := rfl

/-- Sign relation `arrIncNeg = -arrIncPos`. -/
lemma arrIncNeg_eq_neg (k : Fin K) (j : ℕ) (ω : Ω) :
    net.arrIncNeg P k j ω = -net.arrIncPos P k j ω := by simp

/-- Centered positive-direction service increment $\mu_l \eta_l^{(j+1)} - 1$. -/
def servIncPos (l : Fin K) (j : ℕ) (ω : Ω) : ℝ :=
  net.servRate P l * (net.servGap l (j + 1) ω : ℝ) - 1

/-- Pointwise evaluation of `servIncPos`. -/
@[simp, grind =]
lemma servIncPos_apply (l : Fin K) (j : ℕ) (ω : Ω) :
    net.servIncPos P l j ω = net.servRate P l * (net.servGap l (j + 1) ω : ℝ) - 1 := rfl

/-- Centered negative-direction service increment $1 - \mu_l \eta_l^{(j+1)}$. -/
def servIncNeg (l : Fin K) (j : ℕ) (ω : Ω) : ℝ :=
  1 - net.servRate P l * (net.servGap l (j + 1) ω : ℝ)

/-- Pointwise evaluation of `servIncNeg`. -/
@[simp, grind =]
lemma servIncNeg_apply (l : Fin K) (j : ℕ) (ω : Ω) :
    net.servIncNeg P l j ω = 1 - net.servRate P l * (net.servGap l (j + 1) ω : ℝ) := rfl

/-- Sign relation `servIncNeg = -servIncPos`. -/
lemma servIncNeg_eq_neg (l : Fin K) (j : ℕ) (ω : Ω) :
    net.servIncNeg P l j ω = -net.servIncPos P l j ω := by simp

/-- Centered positive-direction routing increment
$\mathbf{1}_{\{\zeta_l^{(j)} = k+1\}} - P_{lk}$. -/
def routeIncPos (l k : Fin K) (j : ℕ) (ω : Ω) : ℝ :=
  (if net.route l j ω = k.succ then (1 : ℝ) else 0) - net.routingMatrix P l k

/-- Pointwise evaluation of `routeIncPos`. -/
@[simp, grind =]
lemma routeIncPos_apply (l k : Fin K) (j : ℕ) (ω : Ω) :
    net.routeIncPos P l k j ω =
      (if net.route l j ω = k.succ then (1 : ℝ) else 0) - net.routingMatrix P l k := rfl

/-- Centered negative-direction routing increment
$P_{lk} - \mathbf{1}_{\{\zeta_l^{(j)} = k+1\}}$. -/
def routeIncNeg (l k : Fin K) (j : ℕ) (ω : Ω) : ℝ :=
  net.routingMatrix P l k - if net.route l j ω = k.succ then (1 : ℝ) else 0

/-- Pointwise evaluation of `routeIncNeg`. -/
@[simp, grind =]
lemma routeIncNeg_apply (l k : Fin K) (j : ℕ) (ω : Ω) :
    net.routeIncNeg P l k j ω =
      net.routingMatrix P l k - if net.route l j ω = k.succ then (1 : ℝ) else 0 := rfl

/-- Sign relation `routeIncNeg = -routeIncPos`. -/
lemma routeIncNeg_eq_neg (l k : Fin K) (j : ℕ) (ω : Ω) :
    net.routeIncNeg P l k j ω = -net.routeIncPos P l k j ω := by simp

end GeneralizedJacksonNetwork

private lemma abs_renewal_sub_le {Ω : Type*} {g : ℕ → Ω → ℝ≥0} {r : ℝ} (hr : 0 < r) {T : ℝ≥0}
    {b : ℝ} (hb : 0 < b) {ω : Ω} (hlim : Tendsto (fun n ↦ arrival g n ω) atTop atTop)
    (h1 : ¬ ∃ m ≤ ⌈r * (T : ℝ) + b⌉₊,
      b - 1 ≤ ∑ j ∈ Finset.range m, (1 - r * (g (j + 1) ω : ℝ)))
    (h2 : ¬ b / (2 * r) < (g 0 ω : ℝ))
    (h3 : ¬ ∃ m ≤ ⌊r * (T : ℝ)⌋₊,
      b / 2 ≤ ∑ j ∈ Finset.range m, (r * (g (j + 1) ω : ℝ) - 1))
    {t : ℝ≥0} (ht : t ≤ T) :
    |(renewalCountNat g t ω : ℝ) - r * (t : ℝ)| ≤ b := by
  have hrc : renewalCountNat (fun n (_ : Unit) ↦ g n ω) t () = renewalCountNat g t ω :=
    renewalCountNat_comp g (fun _ : Unit ↦ ω) t ()
  have hlim' : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, g i ω) atTop atTop := by
    simpa only [arrival_def] using hlim
  rw [abs_le]
  constructor
  · by_contra hlt; push Not at hlt
    obtain ⟨i, hi_mem, hi_lt⟩ := exists_lt_sub_arrival_of_sub_count_ge hr.le hb hlim'
      (NNReal.coe_le_coe.mpr ht) (by rw [hrc]; linarith)
    rw [Finset.mem_Icc] at hi_mem
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hsum : ∑ j ∈ Finset.range (m + 1), (g j ω : ℝ) =
        (g 0 ω : ℝ) + ∑ j ∈ Finset.range m, (g (j + 1) ω : ℝ) := by
      rw [Finset.sum_range_succ', add_comm]
    have hinc : ∑ j ∈ Finset.range m, (r * (g (j + 1) ω : ℝ) - 1) =
        r * (∑ j ∈ Finset.range m, (g (j + 1) ω : ℝ)) - (m : ℝ) := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
    push Not at h2
    have hg0 : r * (g 0 ω : ℝ) ≤ b / 2 := by
      have hmul := mul_le_mul_of_nonneg_left h2 hr.le
      have hsimp : r * (b / (2 * r)) = b / 2 := by field_simp [hr.ne']
      linarith
    rw [hsum, Nat.cast_succ] at hi_lt
    exact h3 ⟨m, Nat.le_of_succ_le_succ hi_mem.2, by linarith⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨_, i, hi_mem, hi_le⟩ := exists_le_arrival_sub_of_count_sub_ge hr.le T.2 hb hlim'
      (NNReal.coe_le_coe.mpr ht) (by rw [hrc]; linarith)
    rw [Finset.mem_Icc] at hi_mem
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hsum : ∑ j ∈ Finset.range (m + 1), (g j ω : ℝ) =
        (g 0 ω : ℝ) + ∑ j ∈ Finset.range m, (g (j + 1) ω : ℝ) := by
      rw [Finset.sum_range_succ', add_comm]
    have hinc : ∑ j ∈ Finset.range m, (1 - r * (g (j + 1) ω : ℝ)) =
        (m : ℝ) - r * (∑ j ∈ Finset.range m, (g (j + 1) ω : ℝ)) := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hg0_nn : 0 ≤ r * (g 0 ω : ℝ) := mul_nonneg hr.le (g 0 ω).2
    rw [hsum, Nat.cast_succ] at hi_le
    exact h1 ⟨m, Nat.le_of_succ_le hi_mem.2, by linarith⟩

namespace IsStationarySubcriticalGJN

variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {net : GeneralizedJacksonNetwork K Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (hnet : IsStationarySubcriticalGJN net P)

include hnet

omit [IsProbabilityMeasure P] in
/-- Measurability of `arrIncPos`. -/
lemma measurable_arrIncPos (k : Fin K) (j : ℕ) : Measurable (net.arrIncPos P k j) :=
  (measurable_const.mul (measurable_coe_nnreal_real.comp (hnet.arrGap_meas k (j + 1)))).sub
    measurable_const

omit [IsProbabilityMeasure P] in
/-- Measurability of `arrIncNeg`. -/
lemma measurable_arrIncNeg (k : Fin K) (j : ℕ) : Measurable (net.arrIncNeg P k j) :=
  measurable_const.sub
    (measurable_const.mul (measurable_coe_nnreal_real.comp (hnet.arrGap_meas k (j + 1))))

omit [IsProbabilityMeasure P] in
/-- Mutual independence of `arrIncPos` across `j : ℕ`. -/
lemma iIndepFun_arrIncPos (k : Fin K) : iIndepFun (net.arrIncPos P k) P :=
  (hnet.arrGap_indep k).comp (fun _ u ↦ net.arrRate P k * (u : ℝ) - 1) fun _ ↦
    (measurable_const.mul measurable_coe_nnreal_real).sub measurable_const

omit [IsProbabilityMeasure P] in
/-- Mutual independence of `arrIncNeg` across `j : ℕ`. -/
lemma iIndepFun_arrIncNeg (k : Fin K) : iIndepFun (net.arrIncNeg P k) P :=
  (hnet.arrGap_indep k).comp (fun _ u ↦ 1 - net.arrRate P k * (u : ℝ)) fun _ ↦
    measurable_const.sub (measurable_const.mul measurable_coe_nnreal_real)

omit [IsProbabilityMeasure P] in
/-- Identical distribution of `arrIncPos` to index `0`. -/
lemma identDistrib_arrIncPos (k : Fin K) (j : ℕ) :
    IdentDistrib (net.arrIncPos P k j) (net.arrIncPos P k 0) P P :=
  (hnet.arrGap_ident k j).comp
    ((measurable_const.mul measurable_coe_nnreal_real).sub measurable_const)

omit [IsProbabilityMeasure P] in
/-- Identical distribution of `arrIncNeg` to index `0`. -/
lemma identDistrib_arrIncNeg (k : Fin K) (j : ℕ) :
    IdentDistrib (net.arrIncNeg P k j) (net.arrIncNeg P k 0) P P :=
  (hnet.arrGap_ident k j).comp
    (measurable_const.sub (measurable_const.mul measurable_coe_nnreal_real))

/-- Zero expectation of `arrIncPos`. -/
lemma integral_arrIncPos (k : Fin K) (j : ℕ) : ∫ ω, net.arrIncPos P k j ω ∂P = 0 := by
  have hid := (hnet.arrGap_ident k j).comp measurable_coe_nnreal_real
  have hint : Integrable (fun ω ↦ (net.arrGap k (j + 1) ω : ℝ)) P :=
    hid.integrable_iff.mpr (hnet.arrGap_mean_int k)
  have heq : ∫ ω, (net.arrGap k (j + 1) ω : ℝ) ∂P = ∫ ω, (net.arrGap k 1 ω : ℝ) ∂P :=
    hid.integral_eq
  simp only [GeneralizedJacksonNetwork.arrIncPos_apply]
  rw [integral_sub (hint.const_mul _) (integrable_const 1), integral_const_mul, heq,
    GeneralizedJacksonNetwork.arrRate_def, inv_mul_cancel₀ (hnet.arrGap_mean_pos k).ne',
    integral_const, probReal_univ, one_smul, sub_self]

/-- Zero expectation of `arrIncNeg`. -/
lemma integral_arrIncNeg (k : Fin K) (j : ℕ) : ∫ ω, net.arrIncNeg P k j ω ∂P = 0 := by
  simp_rw [net.arrIncNeg_eq_neg, integral_neg, hnet.integral_arrIncPos k j, neg_zero]

omit [IsProbabilityMeasure P] in
/-- Measurability of `servIncPos`. -/
lemma measurable_servIncPos (l : Fin K) (j : ℕ) : Measurable (net.servIncPos P l j) :=
  (measurable_const.mul (measurable_coe_nnreal_real.comp (hnet.servGap_meas l (j + 1)))).sub
    measurable_const

omit [IsProbabilityMeasure P] in
/-- Measurability of `servIncNeg`. -/
lemma measurable_servIncNeg (l : Fin K) (j : ℕ) : Measurable (net.servIncNeg P l j) :=
  measurable_const.sub
    (measurable_const.mul (measurable_coe_nnreal_real.comp (hnet.servGap_meas l (j + 1))))

omit [IsProbabilityMeasure P] in
/-- Mutual independence of `servIncPos` across `j : ℕ`. -/
lemma iIndepFun_servIncPos (l : Fin K) : iIndepFun (net.servIncPos P l) P :=
  (hnet.servGap_indep l).comp (fun _ u ↦ net.servRate P l * (u : ℝ) - 1) fun _ ↦
    (measurable_const.mul measurable_coe_nnreal_real).sub measurable_const

omit [IsProbabilityMeasure P] in
/-- Mutual independence of `servIncNeg` across `j : ℕ`. -/
lemma iIndepFun_servIncNeg (l : Fin K) : iIndepFun (net.servIncNeg P l) P :=
  (hnet.servGap_indep l).comp (fun _ u ↦ 1 - net.servRate P l * (u : ℝ)) fun _ ↦
    measurable_const.sub (measurable_const.mul measurable_coe_nnreal_real)

omit [IsProbabilityMeasure P] in
/-- Identical distribution of `servIncPos` to index `0`. -/
lemma identDistrib_servIncPos (l : Fin K) (j : ℕ) :
    IdentDistrib (net.servIncPos P l j) (net.servIncPos P l 0) P P :=
  (hnet.servGap_ident l j).comp
    ((measurable_const.mul measurable_coe_nnreal_real).sub measurable_const)

omit [IsProbabilityMeasure P] in
/-- Identical distribution of `servIncNeg` to index `0`. -/
lemma identDistrib_servIncNeg (l : Fin K) (j : ℕ) :
    IdentDistrib (net.servIncNeg P l j) (net.servIncNeg P l 0) P P :=
  (hnet.servGap_ident l j).comp
    (measurable_const.sub (measurable_const.mul measurable_coe_nnreal_real))

/-- Zero expectation of `servIncPos`. -/
lemma integral_servIncPos (l : Fin K) (j : ℕ) : ∫ ω, net.servIncPos P l j ω ∂P = 0 := by
  have hid := (hnet.servGap_ident l j).comp measurable_coe_nnreal_real
  have hint : Integrable (fun ω ↦ (net.servGap l (j + 1) ω : ℝ)) P :=
    hid.integrable_iff.mpr (hnet.servGap_mean_int l)
  have heq : ∫ ω, (net.servGap l (j + 1) ω : ℝ) ∂P = ∫ ω, (net.servGap l 1 ω : ℝ) ∂P :=
    hid.integral_eq
  simp only [GeneralizedJacksonNetwork.servIncPos_apply]
  rw [integral_sub (hint.const_mul _) (integrable_const 1), integral_const_mul, heq,
    GeneralizedJacksonNetwork.servRate_def, inv_mul_cancel₀ (hnet.servGap_mean_pos l).ne',
    integral_const, probReal_univ, one_smul, sub_self]

/-- Zero expectation of `servIncNeg`. -/
lemma integral_servIncNeg (l : Fin K) (j : ℕ) : ∫ ω, net.servIncNeg P l j ω ∂P = 0 := by
  simp_rw [net.servIncNeg_eq_neg, integral_neg, hnet.integral_servIncPos l j, neg_zero]

omit [IsProbabilityMeasure P] in
/-- Measurability of `routeIncPos`. -/
lemma measurable_routeIncPos (l k : Fin K) (j : ℕ) : Measurable (net.routeIncPos P l k j) :=
  (Measurable.ite (hnet.route_meas l j (measurableSet_singleton k.succ))
    measurable_const measurable_const).sub measurable_const

omit [IsProbabilityMeasure P] in
/-- Measurability of `routeIncNeg`. -/
lemma measurable_routeIncNeg (l k : Fin K) (j : ℕ) : Measurable (net.routeIncNeg P l k j) :=
  measurable_const.sub (Measurable.ite (hnet.route_meas l j (measurableSet_singleton k.succ))
    measurable_const measurable_const)

omit [IsProbabilityMeasure P] in
/-- Mutual independence of `routeIncPos` across `j : ℕ`. -/
lemma iIndepFun_routeIncPos (l k : Fin K) : iIndepFun (net.routeIncPos P l k) P :=
  (hnet.route_indep l).comp
    (fun _ (x : Fin (K + 1)) ↦ (if x = k.succ then (1 : ℝ) else 0) - net.routingMatrix P l k)
    fun _ ↦ measurable_of_countable _

omit [IsProbabilityMeasure P] in
/-- Mutual independence of `routeIncNeg` across `j : ℕ`. -/
lemma iIndepFun_routeIncNeg (l k : Fin K) : iIndepFun (net.routeIncNeg P l k) P :=
  (hnet.route_indep l).comp
    (fun _ (x : Fin (K + 1)) ↦ net.routingMatrix P l k - if x = k.succ then (1 : ℝ) else 0)
    fun _ ↦ measurable_of_countable _

omit [IsProbabilityMeasure P] in
/-- Identical distribution of `routeIncPos` to index `0`. -/
lemma identDistrib_routeIncPos (l k : Fin K) (j : ℕ) :
    IdentDistrib (net.routeIncPos P l k j) (net.routeIncPos P l k 0) P P :=
  (hnet.route_ident l j).comp (u := fun x : Fin (K + 1) ↦
    (if x = k.succ then (1 : ℝ) else 0) - net.routingMatrix P l k) (measurable_of_countable _)

omit [IsProbabilityMeasure P] in
/-- Identical distribution of `routeIncNeg` to index `0`. -/
lemma identDistrib_routeIncNeg (l k : Fin K) (j : ℕ) :
    IdentDistrib (net.routeIncNeg P l k j) (net.routeIncNeg P l k 0) P P :=
  (hnet.route_ident l j).comp (u := fun x : Fin (K + 1) ↦
    net.routingMatrix P l k - if x = k.succ then (1 : ℝ) else 0) (measurable_of_countable _)

/-- Zero expectation of `routeIncPos`. -/
lemma integral_routeIncPos (l k : Fin K) (j : ℕ) : ∫ ω, net.routeIncPos P l k j ω ∂P = 0 := by
  let S : Set Ω := {ω | net.route l j ω = k.succ}
  have hS_meas : MeasurableSet S := hnet.route_meas l j (measurableSet_singleton k.succ)
  have hind : net.routeIncPos P l k j = fun ω ↦
      S.indicator (fun _ ↦ (1 : ℝ)) ω - net.routingMatrix P l k := by
    funext ω; simp only [GeneralizedJacksonNetwork.routeIncPos_apply]
    by_cases h : net.route l j ω = k.succ <;> simp [S, h]
  have hint : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hprob : P.real S = net.routingMatrix P l k := by
    have heq := (hnet.route_ident l j).measure_mem_eq (measurableSet_singleton k.succ)
    simpa only [GeneralizedJacksonNetwork.routingMatrix_apply, measureReal_def, S, Set.preimage,
      Set.mem_singleton_iff] using congrArg ENNReal.toReal heq
  rw [hind, integral_sub hint (integrable_const _), integral_indicator_const _ hS_meas,
    integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul, hprob, sub_self]

/-- Zero expectation of `routeIncNeg`. -/
lemma integral_routeIncNeg (l k : Fin K) (j : ℕ) : ∫ ω, net.routeIncNeg P l k j ω ∂P = 0 := by
  simp_rw [net.routeIncNeg_eq_neg, integral_neg, hnet.integral_routeIncPos l k j, neg_zero]

/-- Uniform bound `|routeIncPos P l k j ω| ≤ 1`. -/
lemma abs_routeIncPos_le_one (l k : Fin K) (j : ℕ) (ω : Ω) :
    |net.routeIncPos P l k j ω| ≤ 1 := by
  have hP := hnet.isSubstochasticRouting
  have h0 : 0 ≤ net.routingMatrix P l k := hP.nonneg l k
  have h1 : net.routingMatrix P l k ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ hP.nonneg l j) (Finset.mem_univ k)).trans (hP.rowSum_le_one l)
  simp only [GeneralizedJacksonNetwork.routeIncPos_apply, abs_le]
  split_ifs <;> constructor <;> linarith

/-- Uniform bound `|routeIncNeg P l k j ω| ≤ 1`. -/
lemma abs_routeIncNeg_le_one (l k : Fin K) (j : ℕ) (ω : Ω) :
    |net.routeIncNeg P l k j ω| ≤ 1 := by
  rw [net.routeIncNeg_eq_neg, abs_neg]; exact hnet.abs_routeIncPos_le_one l k j ω

/-- Primitive oscillation decomposition: for any horizon `T : ℝ≥0` and `a > 0`, letting
`b = a / (4 * K + 4)`, the oscillation tail $\mathbf{P}(E(T) \ge a)$ is bounded above by the sum
of the eight primitive maximal-partial-sum and initial-delay tails (exogenous arrivals upper,
initial arrival delay, exogenous arrivals lower, services upper, initial service delay, services
lower, routing upper, and routing lower). -/
theorem measureReal_oscillation_ge_le [NeZero K] (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    let b : ℝ := a / (4 * (K : ℝ) + 4)
    P.real {ω | a ≤ net.oscillation P T ω} ≤
      (∑ k : Fin K, P.real {ω | ∃ m ≤ ⌈net.arrRate P k * (T : ℝ) + b⌉₊,
          b - 1 ≤ ∑ j ∈ Finset.range m, net.arrIncNeg P k j ω}) +
      (∑ k : Fin K, P.real {ω | b / (2 * net.arrRate P k) < (net.arrGap k 0 ω : ℝ)}) +
      (∑ k : Fin K, P.real {ω | ∃ m ≤ ⌊net.arrRate P k * (T : ℝ)⌋₊,
          b / 2 ≤ ∑ j ∈ Finset.range m, net.arrIncPos P k j ω}) +
      (∑ l : Fin K, P.real {ω | ∃ m ≤ ⌈net.servRate P l * (T : ℝ) + b⌉₊,
          b - 1 ≤ ∑ j ∈ Finset.range m, net.servIncNeg P l j ω}) +
      (∑ l : Fin K, P.real {ω | b / (2 * net.servRate P l) < (net.servGap l 0 ω : ℝ)}) +
      (∑ l : Fin K, P.real {ω | ∃ m ≤ ⌊net.servRate P l * (T : ℝ)⌋₊,
          b / 2 ≤ ∑ j ∈ Finset.range m, net.servIncPos P l j ω}) +
      (∑ l : Fin K, ∑ k : Fin K, P.real {ω | ∃ m ≤ ⌊net.servRate P l * (T : ℝ) + b⌋₊,
          b ≤ ∑ j ∈ Finset.range m, net.routeIncPos P l k j ω}) +
      (∑ l : Fin K, ∑ k : Fin K, P.real {ω | ∃ m ≤ ⌊net.servRate P l * (T : ℝ) + b⌋₊,
          b ≤ ∑ j ∈ Finset.range m, net.routeIncNeg P l k j ω}) := by
  intro b
  have hden_pos : (0 : ℝ) < 4 * (K : ℝ) + 4 := by positivity
  have hb_pos : 0 < b := div_pos ha hden_pos
  have ha_eq : (4 * (K : ℝ) + 4) * b = a := mul_div_cancel₀ a hden_pos.ne'
  let E₁ : Fin K → Set Ω := fun k ↦ {ω | ∃ m ≤ ⌈net.arrRate P k * (T : ℝ) + b⌉₊,
    b - 1 ≤ ∑ j ∈ Finset.range m, net.arrIncNeg P k j ω}
  let E₂ : Fin K → Set Ω := fun k ↦ {ω | b / (2 * net.arrRate P k) < (net.arrGap k 0 ω : ℝ)}
  let E₃ : Fin K → Set Ω := fun k ↦ {ω | ∃ m ≤ ⌊net.arrRate P k * (T : ℝ)⌋₊,
    b / 2 ≤ ∑ j ∈ Finset.range m, net.arrIncPos P k j ω}
  let E₄ : Fin K → Set Ω := fun l ↦ {ω | ∃ m ≤ ⌈net.servRate P l * (T : ℝ) + b⌉₊,
    b - 1 ≤ ∑ j ∈ Finset.range m, net.servIncNeg P l j ω}
  let E₅ : Fin K → Set Ω := fun l ↦ {ω | b / (2 * net.servRate P l) < (net.servGap l 0 ω : ℝ)}
  let E₆ : Fin K → Set Ω := fun l ↦ {ω | ∃ m ≤ ⌊net.servRate P l * (T : ℝ)⌋₊,
    b / 2 ≤ ∑ j ∈ Finset.range m, net.servIncPos P l j ω}
  let E₇ : Fin K → Fin K → Set Ω := fun l k ↦ {ω | ∃ m ≤ ⌊net.servRate P l * (T : ℝ) + b⌋₊,
    b ≤ ∑ j ∈ Finset.range m, net.routeIncPos P l k j ω}
  let E₈ : Fin K → Fin K → Set Ω := fun l k ↦ {ω | ∃ m ≤ ⌊net.servRate P l * (T : ℝ) + b⌋₊,
    b ≤ ∑ j ∈ Finset.range m, net.routeIncNeg P l k j ω}
  let U : Set Ω := (⋃ k, E₁ k) ∪ (⋃ k, E₂ k) ∪ (⋃ k, E₃ k) ∪ (⋃ l, E₄ l) ∪
    (⋃ l, E₅ l) ∪ (⋃ l, E₆ l) ∪ (⋃ l, ⋃ k, E₇ l k) ∪ (⋃ l, ⋃ k, E₈ l k)
  have hae_sub : ∀ᵐ ω ∂P, ω ∈ {ω | a ≤ net.oscillation P T ω} → ω ∈ U := by
    filter_upwards [ae_all_iff.mpr hnet.ae_A_zero, ae_all_iff.mpr hnet.ae_tendsto_arrGap,
      ae_all_iff.mpr hnet.ae_tendsto_servGap] with ω hA0 hA hS ha_le
    by_contra hnotU
    simp only [U, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnotU
    rcases hnotU with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    have hcA : ∀ k, ∀ t ≤ T, |net.centeredArr P k t ω| ≤ b := fun k t ht ↦
      abs_renewal_sub_le (hnet.arrRate_pos k) hb_pos (hA k) (h1 k) (h2 k) (h3 k) ht
    have hcS : ∀ l, ∀ u ≤ T, |net.centeredServ P l u ω| ≤ b := fun l u hu ↦
      abs_renewal_sub_le (hnet.servRate_pos l) hb_pos (hS l) (h4 l) (h5 l) (h6 l) hu
    have hS_le : ∀ l, net.S l T ω ≤ ⌊net.servRate P l * (T : ℝ) + b⌋₊ := fun l ↦ by
      have h := (abs_le.mp (hcS l T le_rfl)).2
      rw [GeneralizedJacksonNetwork.centeredServ_apply] at h
      exact Nat.le_floor (by linarith)
    have hcR : ∀ l k, ∀ m ≤ ⌊net.servRate P l * (T : ℝ) + b⌋₊,
        |net.centeredRoute P l k m ω| ≤ b := fun l k m hm ↦ by
      have hpos : ∑ j ∈ Finset.range m, net.routeIncPos P l k j ω =
          net.centeredRoute P l k m ω := by
        simp only [GeneralizedJacksonNetwork.routeIncPos_apply, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          GeneralizedJacksonNetwork.centeredRoute_apply, GeneralizedJacksonNetwork.Phi_apply,
          Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        ring
      have hneg : ∑ j ∈ Finset.range m, net.routeIncNeg P l k j ω =
          -net.centeredRoute P l k m ω := by
        rw [show (∑ j ∈ Finset.range m, net.routeIncNeg P l k j ω) =
            ∑ j ∈ Finset.range m, -net.routeIncPos P l k j ω from
          Finset.sum_congr rfl fun j _ ↦ net.routeIncNeg_eq_neg P l k j ω,
          Finset.sum_neg_distrib, hpos]
      have hp : ¬ b ≤ net.centeredRoute P l k m ω := fun hle ↦ h7 l k ⟨m, hm, by rwa [hpos]⟩
      have hn : ¬ b ≤ -net.centeredRoute P l k m ω := fun hle ↦ h8 l k ⟨m, hm, by rwa [hneg]⟩
      rw [abs_le]; constructor <;> linarith
    have hP := hnet.isSubstochasticRouting
    have hosc_le : net.oscillation P T ω ≤ (4 * (K : ℝ) + 3) * b := by
      rw [GeneralizedJacksonNetwork.oscillation_def]
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, ⟨le_rfl, zero_le⟩⟩⟩
      refine ciSup_le fun ⟨t, _, htT⟩ ↦ ?_
      have hQ_meas := fun l ↦ hnet.Q_path_measurable l ω
      have hA_term : |net.centeredArr P k t ω - net.centeredArr P k 0 ω| ≤ b := by
        rw [show net.centeredArr P k 0 ω = 0 by
          rw [GeneralizedJacksonNetwork.centeredArr_apply, hA0 k]; simp, sub_zero]
        exact hcA k t htT
      have hD_term : ∀ l, |net.centeredDep P l t ω - net.centeredDep P l 0 ω| ≤ 2 * b := fun l ↦ by
        have h1' := hcS l (net.busyTime l t ω) ((net.busyTime_le (hQ_meas l) t).trans htT)
        have h2' := hcS l 0 zero_le
        simp only [GeneralizedJacksonNetwork.centeredDep_apply,
          GeneralizedJacksonNetwork.busyTime_zero]
        linarith [abs_sub (net.centeredServ P l (net.busyTime l t ω) ω) (net.centeredServ P l 0 ω)]
      have hR_term : ∀ l, |net.centeredRoute P l k (net.D l t ω) ω -
          net.centeredRoute P l k (net.D l 0 ω) ω| ≤ 2 * b := fun l ↦ by
        have hDt : net.D l t ω ≤ ⌊net.servRate P l * (T : ℝ) + b⌋₊ :=
          (monotone_renewalCountNat (net.servGap l) ω
            ((net.busyTime_le (hQ_meas l) t).trans htT)).trans (hS_le l)
        have hD0 : net.D l 0 ω ≤ ⌊net.servRate P l * (T : ℝ) + b⌋₊ :=
          (monotone_renewalCountNat (net.servGap l) ω
            (by rw [GeneralizedJacksonNetwork.busyTime_zero]; exact zero_le)).trans (hS_le l)
        linarith [hcR l k (net.D l t ω) hDt, hcR l k (net.D l 0 ω) hD0,
          abs_sub (net.centeredRoute P l k (net.D l t ω) ω)
            (net.centeredRoute P l k (net.D l 0 ω) ω)]
      have hsumR : |∑ l : Fin K, (net.centeredRoute P l k (net.D l t ω) ω -
          net.centeredRoute P l k (net.D l 0 ω) ω)| ≤ (K : ℝ) * (2 * b) := by
        calc |∑ l : Fin K, _| ≤ ∑ l : Fin K, (2 * b) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ hR_term l)
          _ = (K : ℝ) * (2 * b) := by simp
      have hsumD : |∑ l : Fin K, net.routingMatrix P l k *
          (net.centeredDep P l t ω - net.centeredDep P l 0 ω)| ≤ (K : ℝ) * (2 * b) := by
        have hle1 : ∀ l, net.routingMatrix P l k ≤ 1 := fun l ↦
          (Finset.single_le_sum (fun j _ ↦ hP.nonneg l j) (Finset.mem_univ k)).trans
            (hP.rowSum_le_one l)
        calc |∑ l : Fin K, _| ≤ ∑ l : Fin K, (2 * b) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
                rw [abs_mul, abs_of_nonneg (hP.nonneg l k)]
                exact (mul_le_mul (hle1 l) (hD_term l) (abs_nonneg _) zero_le_one).trans_eq
                  (one_mul _))
          _ = (K : ℝ) * (2 * b) := by simp
      rw [netInputIncrement_zero_expand]
      linarith [hD_term k,
        abs_sub ((net.centeredArr P k t ω - net.centeredArr P k 0 ω) +
          ∑ l : Fin K, (net.centeredRoute P l k (net.D l t ω) ω -
            net.centeredRoute P l k (net.D l 0 ω) ω) +
          ∑ l : Fin K, net.routingMatrix P l k *
            (net.centeredDep P l t ω - net.centeredDep P l 0 ω))
          (net.centeredDep P k t ω - net.centeredDep P k 0 ω),
        abs_add_le ((net.centeredArr P k t ω - net.centeredArr P k 0 ω) +
          ∑ l : Fin K, (net.centeredRoute P l k (net.D l t ω) ω -
            net.centeredRoute P l k (net.D l 0 ω) ω))
          (∑ l : Fin K, net.routingMatrix P l k *
            (net.centeredDep P l t ω - net.centeredDep P l 0 ω)),
        abs_add_le (net.centeredArr P k t ω - net.centeredArr P k 0 ω)
          (∑ l : Fin K, (net.centeredRoute P l k (net.D l t ω) ω -
            net.centeredRoute P l k (net.D l 0 ω) ω))]
    linarith [ha_le, hosc_le]
  have hP_le : P.real {ω | a ≤ net.oscillation P T ω} ≤ P.real U :=
    ENNReal.toReal_mono (measure_ne_top P U) (measure_mono_ae hae_sub)
  have hiU : ∀ (f : Fin K → Set Ω), P.real (⋃ i, f i) ≤ ∑ i, P.real (f i) := fun f ↦ by
    simpa only [Finset.mem_univ, Set.iUnion_true] using
      measureReal_biUnion_finset_le (μ := P) (Finset.univ : Finset (Fin K)) f
  have hiU2 : ∀ (f : Fin K → Fin K → Set Ω),
      P.real (⋃ l, ⋃ k, f l k) ≤ ∑ l, ∑ k, P.real (f l k) := fun f ↦
    (hiU fun l ↦ ⋃ k, f l k).trans (Finset.sum_le_sum fun l _ ↦ hiU (f l))
  have hU_le : P.real U ≤ P.real (⋃ k, E₁ k) + P.real (⋃ k, E₂ k) + P.real (⋃ k, E₃ k) +
      P.real (⋃ l, E₄ l) + P.real (⋃ l, E₅ l) + P.real (⋃ l, E₆ l) +
      P.real (⋃ l, ⋃ k, E₇ l k) + P.real (⋃ l, ⋃ k, E₈ l k) := by
    have hstep := fun (A B : Set Ω) ↦ measureReal_union_le (μ := P) A B
    have h2 := hstep (⋃ k, E₁ k) (⋃ k, E₂ k)
    have h3 := (hstep _ (⋃ k, E₃ k)).trans (add_le_add_left h2 _)
    have h4 := (hstep _ (⋃ l, E₄ l)).trans (add_le_add_left h3 _)
    have h5 := (hstep _ (⋃ l, E₅ l)).trans (add_le_add_left h4 _)
    have h6 := (hstep _ (⋃ l, E₆ l)).trans (add_le_add_left h5 _)
    have h7 := (hstep _ (⋃ l, ⋃ k, E₇ l k)).trans (add_le_add_left h6 _)
    exact (hstep _ (⋃ l, ⋃ k, E₈ l k)).trans (add_le_add_left h7 _)
  linarith [hiU E₁, hiU E₂, hiU E₃, hiU E₄, hiU E₅, hiU E₆, hiU2 E₇, hiU2 E₈]

end IsStationarySubcriticalGJN

end OscillationDecomposition

end Papers.arxiv_2511_00873
