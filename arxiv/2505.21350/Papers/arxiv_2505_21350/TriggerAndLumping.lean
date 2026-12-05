module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Heidergott, Frank den Hollander, Ines
   Lindner, Azadeh Parvaneh, "Optimal Structure of Signal Networks for Efficient Information
   Aggregation", arXiv:2505.21350, https://arxiv.org/abs/2505.21350. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21350.NetworkModel

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Trigger Hitting Times, Optimal Key-Node Count, and Key-Node Lumpability

This module formalizes the trigger hitting times, optimal key-node selection rule, conditional
activation-rate limit, mean-field generator, and Kemeny--Snell strong lumpability onto the
$(k + 1)$-state key-node birth-death generator from Sections 2.1--2.3 of Heidergott,
den Hollander, Lindner, and Parvaneh (`arXiv:2505.21350`):
1. **Trigger hitting times and optimal key-node count**: `ℝ≥0∞`-valued hitting times
   `networkTriggerTime` ($\tau^\gamma$) and `keyNodesTriggerTime` ($\tau_k$), monotonicity,
   boundary evaluations at $k = 0$ and $k = n$, critical and optimal key-node counts
   `critKeyNodesLower`, `critKeyNodesUpper`, and `optimalKeyNodes` with exact closest-expectation
   optimality on $\{1, \ldots, n\}$, and the conditional hazard-rate limit.
2. **Mean-field and homogeneity Markov generators with exact Kemeny--Snell strong lumpability**:
   key-node count `keyNodeCount` and partition `keyNodeCountSet` ($S_0, \ldots, S_k$),
   mean-field generators `nodeMeanFieldGen` and `meanFieldNetworkGen`, the $(k + 1)$-state
   birth-death generator `keyNodesGenerator`, and exact Kemeny--Snell strong lumpability
   projecting `meanFieldNetworkGen` onto `keyNodesGenerator` along `keyNodeCount`.

## Main declarations

* `Papers.arxiv_2505_21350.networkTriggerTime`,
  `Papers.arxiv_2505_21350.keyNodesTriggerTime`,
  `Papers.arxiv_2505_21350.keyNodesTriggerTime_eq_networkTriggerTime_one`,
  `Papers.arxiv_2505_21350.critKeyNodesLower`,
  `Papers.arxiv_2505_21350.critKeyNodesUpper`,
  `Papers.arxiv_2505_21350.optimalKeyNodes`,
  `Papers.arxiv_2505_21350.abs_sub_optimalKeyNodes_le`,
  `Papers.arxiv_2505_21350.tendsto_activationRate_of_hasDerivWithinAt`,
  `Papers.arxiv_2505_21350.tendsto_activationRate_of_hasDerivAt`.
* `Papers.arxiv_2505_21350.keyNodeCount`,
  `Papers.arxiv_2505_21350.keyNodeCountSet`,
  `Papers.arxiv_2505_21350.nodeMeanFieldGen`,
  `Papers.arxiv_2505_21350.meanFieldNetworkGen`,
  `Papers.arxiv_2505_21350.meanFieldNetworkGen_eq_signalNetworkGenerator`,
  `Papers.arxiv_2505_21350.keyNodesGenerator`,
  `Papers.arxiv_2505_21350.isMarkovGenerator_keyNodesGenerator`,
  `Papers.arxiv_2505_21350.meanFieldNetworkGen_mul_detKernel_keyNodeCount`,
  `Papers.arxiv_2505_21350.isStronglyLumpable_meanFieldNetworkGen`,
  `Papers.arxiv_2505_21350.lumpedMatrix_meanFieldNetworkGen`.

## Source correspondence

`Signal_network.tex` (`arXiv:2505.21350`):
* `\label{ss.model}` (Section 2.1): `networkTriggerTime`, `keyNodesTriggerTime`,
  `networkTriggerTime_mono`, `keyNodesTriggerTime_mono`, `lintegral_keyNodesTriggerTime_mono`,
  `keyNodesTriggerTime_zero`, `keyNodesTriggerTime_eq_networkTriggerTime_one`,
  `critKeyNodesLower`, `critKeyNodesUpper`, `optimalKeyNodes`, `critKeyNodesLower_mem_Icc`,
  `critKeyNodesUpper_mem_Icc`, `optimalKeyNodes_mem_Icc`, `critKeyNodesLower_of_forall_gt`,
  `critKeyNodesUpper_of_forall_lt`, `abs_sub_optimalKeyNodes_le`.
* `\label{rem:act}` (Remark 2.1): `tendsto_activationRate_of_hasDerivWithinAt`,
  `tendsto_activationRate_of_hasDerivAt`.
* `\label{ss.MF}` (Section 2.2): `nodeMeanFieldGen`, `meanFieldNetworkGen`,
  `isMarkovGenerator_meanFieldNetworkGen`, `meanFieldNetworkGen_eq_signalNetworkGenerator`.
* `\label{ss.H}` (Section 2.3): `keyNodeCount`, `keyNodeCountSet`,
  `mem_keyNodeCountSet_iff_keyNodeCount`, `pairwiseDisjoint_keyNodeCountSet`,
  `iUnion_keyNodeCountSet`, `passiveConfig_mem_keyNodeCountSet_zero`,
  `mem_keyNodeCountSet_last_iff`, `keyNodesGenerator`, `isMarkovGenerator_keyNodesGenerator`,
  `meanFieldNetworkGen_mul_detKernel_keyNodeCount`, `isStronglyLumpable_meanFieldNetworkGen`,
  `lumpedMatrix_meanFieldNetworkGen`.

## Formalization Notes

None. (Note: Section 2.3 prose prints $(q_{i,j}(t))_{0 \le i,j \le k-1}$ before immediately
listing transitions over all $k + 1$ states $S_0, \ldots, S_k$ with $1 \le i \le k$; here
`keyNodesGenerator` is indexed on `Fin (k + 1)`.)
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2505_21350

/-! ### 1. Trigger hitting times, optimal key-node count, and activation rate limit -/

section TriggerTimes
variable {Ω : Type*} {n : ℕ}

/-- First hitting time $\tau^\gamma = \inf\{t \ge 0 : a(X_t(\omega)) \ge \gamma\} \in [0, \infty]$
at which the global active fraction reaches threshold $\gamma$ ($\top$ if never reached). -/
noncomputable def networkTriggerTime (γ : ℝ) (X : ℝ → Ω → (Fin n → Bool)) (ω : Ω) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 | γ ≤ activeFraction (X (t : ℝ) ω)}, (t : ℝ≥0∞)

/-- Definitional equality for `networkTriggerTime`. -/
theorem networkTriggerTime_def (γ : ℝ) (X : ℝ → Ω → (Fin n → Bool)) :
    networkTriggerTime γ X =
      fun ω ↦ ⨅ t : {t : ℝ≥0 | γ ≤ activeFraction (X (t : ℝ) ω)}, (t : ℝ≥0∞) := rfl

@[simp, grind =] theorem networkTriggerTime_apply (γ : ℝ) (X : ℝ → Ω → (Fin n → Bool)) (ω : Ω) :
    networkTriggerTime γ X ω =
      ⨅ t : {t : ℝ≥0 | γ ≤ activeFraction (X (t : ℝ) ω)}, (t : ℝ≥0∞) := rfl

/-- First hitting time $\tau_k = \inf\{t \ge 0 : \forall j < k,\ X_{t, j}(\omega) = 1\} \in
[0, \infty]$ at which the first $k$ key nodes are active ($\top$ if never reached). -/
noncomputable def keyNodesTriggerTime (k : ℕ) (X : ℝ → Ω → (Fin n → Bool)) (ω : Ω) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 | ∀ j : Fin n, j.1 < k → X (t : ℝ) ω j = true}, (t : ℝ≥0∞)

/-- Definitional equality for `keyNodesTriggerTime`. -/
theorem keyNodesTriggerTime_def (k : ℕ) (X : ℝ → Ω → (Fin n → Bool)) :
    keyNodesTriggerTime k X =
      fun ω ↦ ⨅ t : {t : ℝ≥0 | ∀ j : Fin n, j.1 < k → X (t : ℝ) ω j = true}, (t : ℝ≥0∞) := rfl

@[simp, grind =] theorem keyNodesTriggerTime_apply (k : ℕ) (X : ℝ → Ω → (Fin n → Bool)) (ω : Ω) :
    keyNodesTriggerTime k X ω =
      ⨅ t : {t : ℝ≥0 | ∀ j : Fin n, j.1 < k → X (t : ℝ) ω j = true}, (t : ℝ≥0∞) := rfl

/-- `networkTriggerTime` is monotone in the activation threshold $\gamma$. -/
theorem networkTriggerTime_mono {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (X : ℝ → Ω → (Fin n → Bool)) (ω : Ω) :
    networkTriggerTime γ₁ X ω ≤ networkTriggerTime γ₂ X ω :=
  le_iInf fun t ↦ iInf_le_of_le ⟨t.1, hγ.trans t.2⟩ le_rfl

/-- `keyNodesTriggerTime` is pathwise monotone in the number $k$ of monitored key nodes. -/
theorem keyNodesTriggerTime_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (X : ℝ → Ω → (Fin n → Bool))
    (ω : Ω) : keyNodesTriggerTime k₁ X ω ≤ keyNodesTriggerTime k₂ X ω :=
  le_iInf fun t ↦ iInf_le_of_le ⟨t.1, fun j hj ↦ t.2 j (hj.trans_le hk)⟩ le_rfl

/-- Expected key-node hitting time $\int^- \tau_k\,\mathrm{d}P$ is monotone in $k$. -/
theorem lintegral_keyNodesTriggerTime_mono [MeasurableSpace Ω] (P : Measure Ω) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (X : ℝ → Ω → (Fin n → Bool)) :
    ∫⁻ ω, keyNodesTriggerTime k₁ X ω ∂P ≤ ∫⁻ ω, keyNodesTriggerTime k₂ X ω ∂P :=
  lintegral_mono fun ω ↦ keyNodesTriggerTime_mono hk X ω

/-- Monitoring zero key nodes triggers immediately at time `0`. -/
theorem keyNodesTriggerTime_zero (X : ℝ → Ω → (Fin n → Bool)) (ω : Ω) :
    keyNodesTriggerTime 0 X ω = 0 := by
  rw [keyNodesTriggerTime_apply]
  exact le_antisymm (iInf_le_of_le ⟨0, fun j hj ↦ absurd hj (Nat.not_lt_zero j.1)⟩ le_rfl) bot_le

/-- For $1 \le n$, monitoring all $n$ nodes coincides with network triggering at threshold
$\gamma = 1$. -/
theorem keyNodesTriggerTime_eq_networkTriggerTime_one (hn : 1 ≤ n)
    (X : ℝ → Ω → (Fin n → Bool)) (ω : Ω) :
    keyNodesTriggerTime n X ω = networkTriggerTime 1 X ω := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hiff (t : ℝ≥0) : (∀ j : Fin n, j.1 < n → X (t : ℝ) ω j = true) ↔
      1 ≤ activeFraction (X (t : ℝ) ω) := by
    rw [activeFraction_def, one_le_div hpos, Nat.cast_le]
    refine ⟨fun hall ↦ ?_, fun hcard j _ ↦ ?_⟩
    · rw [Finset.filter_true_of_mem fun j _ ↦ hall j j.isLt]; simp
    · have hsub : (Finset.univ.filter fun i : Fin n ↦ X (t : ℝ) ω i = true) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hcard)
      have hj : j ∈ Finset.univ.filter (fun i : Fin n ↦ X (t : ℝ) ω i = true) := by
        rw [hsub]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
  exact le_antisymm
    (le_iInf fun t ↦ iInf_le_of_le ⟨t.1, (hiff t.1).mpr t.2⟩ le_rfl)
    (le_iInf fun t ↦ iInf_le_of_le ⟨t.1, (hiff t.1).mp t.2⟩ le_rfl)

end TriggerTimes

section OptimalKeyNodesAndHazard

/-- Lower critical key-node count
$k_c^-(\gamma) = \sup\{1 \le k \le n : \mathbb{E}[\tau_k] \le \mathbb{E}[\tau^\gamma]\} \vee 1$,
with $\sup \emptyset = -\infty$ so $(-\infty) \vee 1 = 1$. -/
noncomputable def critKeyNodesLower (n : ℕ) (expectedGamma : ℝ) (expectedKey : ℕ → ℝ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k ↦ expectedKey k ≤ expectedGamma)).sup id ⊔ 1

/-- Definitional equality for `critKeyNodesLower`. -/
theorem critKeyNodesLower_def (n : ℕ) (expectedGamma : ℝ) (expectedKey : ℕ → ℝ) :
    critKeyNodesLower n expectedGamma expectedKey =
      ((Finset.Icc 1 n).filter (fun k ↦ expectedKey k ≤ expectedGamma)).sup id ⊔ 1 := rfl

/-- Upper critical key-node count
$k_c^+(\gamma) = \inf\{1 \le k \le n : \mathbb{E}[\tau^\gamma] \le \mathbb{E}[\tau_k]\} \wedge n$,
with $\inf \emptyset = +\infty$ so $(+\infty) \wedge n = n$. -/
noncomputable def critKeyNodesUpper (n : ℕ) (expectedGamma : ℝ) (expectedKey : ℕ → ℝ) : ℕ :=
  let S := (Finset.Icc 1 n).filter (fun k ↦ expectedGamma ≤ expectedKey k)
  if h : S.Nonempty then S.min' h else n

/-- Definitional equality for `critKeyNodesUpper`. -/
theorem critKeyNodesUpper_def (n : ℕ) (expectedGamma : ℝ) (expectedKey : ℕ → ℝ) :
    critKeyNodesUpper n expectedGamma expectedKey =
      let S := (Finset.Icc 1 n).filter (fun k ↦ expectedGamma ≤ expectedKey k)
      if h : S.Nonempty then S.min' h else n := rfl

/-- Optimal key-node count $k_c(\gamma) \in \{k_c^-(\gamma), k_c^+(\gamma)\}$ minimizing
$|\mathbb{E}[\tau^\gamma] - \mathbb{E}[\tau_k]|$. -/
noncomputable def optimalKeyNodes (n : ℕ) (expectedGamma : ℝ) (expectedKey : ℕ → ℝ) : ℕ :=
  let km := critKeyNodesLower n expectedGamma expectedKey
  let kp := critKeyNodesUpper n expectedGamma expectedKey
  if |expectedGamma - expectedKey km| ≤ |expectedGamma - expectedKey kp| then km else kp

/-- Definitional equality for `optimalKeyNodes`. -/
theorem optimalKeyNodes_def (n : ℕ) (expectedGamma : ℝ) (expectedKey : ℕ → ℝ) :
    optimalKeyNodes n expectedGamma expectedKey =
      let km := critKeyNodesLower n expectedGamma expectedKey
      let kp := critKeyNodesUpper n expectedGamma expectedKey
      if |expectedGamma - expectedKey km| ≤ |expectedGamma - expectedKey kp| then km else kp := rfl

/-- For $1 \le n$, `critKeyNodesLower n expectedGamma expectedKey` lies in $\{1, \ldots, n\}$. -/
theorem critKeyNodesLower_mem_Icc {n : ℕ} (hn : 1 ≤ n) (expectedGamma : ℝ)
    (expectedKey : ℕ → ℝ) : critKeyNodesLower n expectedGamma expectedKey ∈ Finset.Icc 1 n := by
  rw [critKeyNodesLower_def, Finset.mem_Icc]
  exact ⟨le_sup_right,
    sup_le (Finset.sup_le fun k hk ↦ (Finset.mem_Icc.mp (Finset.mem_of_mem_filter k hk)).2) hn⟩

/-- For $1 \le n$, `critKeyNodesUpper n expectedGamma expectedKey` lies in $\{1, \ldots, n\}$. -/
theorem critKeyNodesUpper_mem_Icc {n : ℕ} (hn : 1 ≤ n) (expectedGamma : ℝ)
    (expectedKey : ℕ → ℝ) : critKeyNodesUpper n expectedGamma expectedKey ∈ Finset.Icc 1 n := by
  rw [critKeyNodesUpper_def]; dsimp only
  split_ifs with h
  · exact Finset.mem_of_mem_filter _ (Finset.min'_mem _ h)
  · exact Finset.mem_Icc.mpr ⟨hn, le_rfl⟩

/-- For $1 \le n$, `optimalKeyNodes n expectedGamma expectedKey` lies in $\{1, \ldots, n\}$. -/
theorem optimalKeyNodes_mem_Icc {n : ℕ} (hn : 1 ≤ n) (expectedGamma : ℝ) (expectedKey : ℕ → ℝ) :
    optimalKeyNodes n expectedGamma expectedKey ∈ Finset.Icc 1 n := by
  rw [optimalKeyNodes_def]; dsimp only
  split_ifs
  · exact critKeyNodesLower_mem_Icc hn expectedGamma expectedKey
  · exact critKeyNodesUpper_mem_Icc hn expectedGamma expectedKey

/-- Boundary evaluation of `critKeyNodesLower` when $\mathbb{E}[\tau^\gamma] < \mathbb{E}[\tau_k]$
for all $1 \le k \le n$. -/
theorem critKeyNodesLower_of_forall_gt {n : ℕ} {expectedGamma : ℝ} {expectedKey : ℕ → ℝ}
    (h : ∀ k ∈ Finset.Icc 1 n, expectedGamma < expectedKey k) :
    critKeyNodesLower n expectedGamma expectedKey = 1 := by
  rw [critKeyNodesLower_def, Finset.filter_eq_empty_iff.mpr fun k hk ↦ (h k hk).not_ge]; simp

/-- Boundary evaluation of `critKeyNodesUpper` when $\mathbb{E}[\tau_k] < \mathbb{E}[\tau^\gamma]$
for all $1 \le k \le n$. -/
theorem critKeyNodesUpper_of_forall_lt {n : ℕ} {expectedGamma : ℝ} {expectedKey : ℕ → ℝ}
    (h : ∀ k ∈ Finset.Icc 1 n, expectedKey k < expectedGamma) :
    critKeyNodesUpper n expectedGamma expectedKey = n := by
  rw [critKeyNodesUpper_def]
  have hemp : (Finset.Icc 1 n).filter (fun k ↦ expectedGamma ≤ expectedKey k) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k hk ↦ (h k hk).not_ge
  simp [hemp]

/-- **Optimality of `optimalKeyNodes`**: whenever $k \mapsto \mathbb{E}[\tau_k]$ is monotone on
$\{1, \ldots, n\}$, `optimalKeyNodes n expectedGamma expectedKey` minimizes
$|\mathbb{E}[\tau^\gamma] - \mathbb{E}[\tau_k]|$ across all $k \in \{1, \ldots, n\}$. -/
theorem abs_sub_optimalKeyNodes_le {n : ℕ} (expectedGamma : ℝ)
    {expectedKey : ℕ → ℝ} (hmono : MonotoneOn expectedKey (Icc 1 n))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    |expectedGamma - expectedKey (optimalKeyNodes n expectedGamma expectedKey)| ≤
      |expectedGamma - expectedKey k| := by
  let km := critKeyNodesLower n expectedGamma expectedKey
  let kp := critKeyNodesUpper n expectedGamma expectedKey
  have hmin : |expectedGamma - expectedKey (optimalKeyNodes n expectedGamma expectedKey)| =
      min |expectedGamma - expectedKey km| |expectedGamma - expectedKey kp| := by
    rw [optimalKeyNodes_def]; dsimp only [km, kp]
    split_ifs with hle
    · exact (min_eq_left hle).symm
    · exact (min_eq_right (le_of_not_ge hle)).symm
  rw [hmin]
  have hk_Icc : k ∈ Icc 1 n := by simpa using hk
  rcases le_total (expectedKey k) expectedGamma with hle | hge
  · refine min_le_of_left_le ?_
    set S := (Finset.Icc 1 n).filter (fun j ↦ expectedKey j ≤ expectedGamma)
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hk, hle⟩
    have hne : S.Nonempty := ⟨k, hkS⟩
    have hmax_mem : S.max' hne ∈ S := Finset.max'_mem S hne
    have hmax_Icc : S.max' hne ∈ Icc 1 n := by simpa using (Finset.mem_filter.mp hmax_mem).1
    have hkm_eq : km = S.max' hne := by
      change critKeyNodesLower n expectedGamma expectedKey = S.max' hne
      rw [critKeyNodesLower_def, ← Finset.sup'_eq_sup hne id, Finset.max'_eq_sup']
      exact sup_eq_left.mpr hmax_Icc.1
    have hfkm_le : expectedKey km ≤ expectedGamma := hkm_eq ▸ (Finset.mem_filter.mp hmax_mem).2
    have hfk_le_fkm : expectedKey k ≤ expectedKey km :=
      hkm_eq ▸ hmono hk_Icc hmax_Icc (Finset.le_max' S k hkS)
    rw [abs_of_nonneg (sub_nonneg.mpr hfkm_le), abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  · refine min_le_of_right_le ?_
    set S := (Finset.Icc 1 n).filter (fun j ↦ expectedGamma ≤ expectedKey j)
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hk, hge⟩
    have hne : S.Nonempty := ⟨k, hkS⟩
    have hkp_eq : kp = S.min' hne := by
      change critKeyNodesUpper n expectedGamma expectedKey = S.min' hne
      rw [critKeyNodesUpper_def]; dsimp only; rw [dite_eq_left hne]
    have hmin_mem : S.min' hne ∈ S := Finset.min'_mem S hne
    have hmin_Icc : S.min' hne ∈ Icc 1 n := by simpa using (Finset.mem_filter.mp hmin_mem).1
    have hfkp_ge : expectedGamma ≤ expectedKey kp := hkp_eq ▸ (Finset.mem_filter.mp hmin_mem).2
    have hfkp_le_fk : expectedKey kp ≤ expectedKey k :=
      hkp_eq ▸ hmono hmin_Icc hk_Icc (Finset.min'_le S k hkS)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfkp_ge),
      abs_sub_comm expectedGamma, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith

/-- Conditional hazard-rate limit for a measurable random time $\tau : \Omega \to [0, \infty]$ at
$t \ge 0$: if $P(\tau \ge t) > 0$ and $s \mapsto P(\tau \ge s)$ has right derivative $-d$ at $t$,
then $\Delta^{-1}\,P(\tau \le t + \Delta \mid \tau \ge t) \to d / P(\tau \ge t)$ as
$\Delta \downarrow 0$. -/
theorem tendsto_activationRate_of_hasDerivWithinAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    {t d : ℝ} (ht : 0 ≤ t) (hsurv : 0 < P.real {ω | ENNReal.ofReal t ≤ τ ω})
    (hderiv : HasDerivWithinAt (fun s ↦ P.real {ω | ENNReal.ofReal s ≤ τ ω}) (-d) (Ici t) t) :
    Tendsto
      (fun Δ : ℝ ↦
        Δ⁻¹ * (P[{ω | τ ω ≤ ENNReal.ofReal (t + Δ)} | {ω | ENNReal.ofReal t ≤ τ ω}]).toReal)
      (𝓝[>] 0) (𝓝 (d / P.real {ω | ENNReal.ofReal t ≤ τ ω})) := by
  set S : ℝ → ℝ := fun s ↦ P.real {ω | ENNReal.ofReal s ≤ τ ω}
  set A : Set Ω := {ω | ENNReal.ofReal t ≤ τ ω}
  have hslope : Tendsto (fun u : ℝ ↦ u⁻¹ * (S t - S (t + u))) (𝓝[>] 0) (𝓝 d) := by
    have hd : Tendsto (slope S t) (𝓝[>] t) (𝓝 (-d)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp (hderiv.mono Ioi_subset_Ici_self)
    have hmap : Tendsto (fun u : ℝ ↦ t + u) (𝓝[>] (0 : ℝ)) (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (((by fun_prop : Continuous fun u : ℝ ↦ t + u).tendsto 0).mono_left
            nhdsWithin_le_nhds),
          eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun u (hu : 0 < u) ↦ by
            change t < t + u; linarith)⟩
    have hcomp := (hd.comp hmap).neg; rw [neg_neg] at hcomp
    exact hcomp.congr fun u ↦ by simp [slope_def_field]; ring
  have hg : Tendsto (fun Δ : ℝ ↦ Δ + Δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (((by fun_prop : Continuous fun Δ : ℝ ↦ Δ + Δ ^ 2).tendsto 0).mono_left
          nhdsWithin_le_nhds),
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun Δ (hΔ : 0 < Δ) ↦ by
          change 0 < Δ + Δ ^ 2; positivity)⟩
  have hupper : Tendsto (fun Δ : ℝ ↦ Δ⁻¹ * (S t - S (t + Δ + Δ ^ 2))) (𝓝[>] 0) (𝓝 d) := by
    have h1pd : Tendsto (fun Δ : ℝ ↦ 1 + Δ) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using (((by fun_prop : Continuous fun Δ : ℝ ↦ 1 + Δ).tendsto 0).mono_left
        nhdsWithin_le_nhds)
    have hprod := h1pd.mul (hslope.comp hg); rw [one_mul] at hprod
    refine hprod.congr' (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun Δ (hΔ : 0 < Δ) ↦ ?_))
    dsimp only [Function.comp_def, Pi.mul_apply]
    have h1ne : (1 : ℝ) + Δ ≠ 0 := by positivity
    have hfac : Δ + Δ ^ 2 = Δ * (1 + Δ) := by ring
    rw [← add_assoc t Δ (Δ ^ 2), hfac, mul_inv_rev, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ h1ne, one_mul]
  have hinter : Tendsto
      (fun Δ : ℝ ↦ Δ⁻¹ * P.real (A ∩ {ω | τ ω ≤ ENNReal.ofReal (t + Δ)})) (𝓝[>] 0) (𝓝 d) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hslope hupper
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun Δ (hΔ : 0 < Δ) ↦ ?_))
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun Δ (hΔ : 0 < Δ) ↦ ?_))
    · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΔ.le)
      have hsub₁ : {ω | ENNReal.ofReal (t + Δ) ≤ τ ω} ⊆ A := fun _ hω ↦
        (ENNReal.ofReal_le_ofReal (by linarith)).trans hω
      rw [← measureReal_sdiff hsub₁ (hτ measurableSet_Ici)]
      exact measureReal_mono fun ω ⟨hωA, hω₁⟩ ↦
        ⟨hωA, le_of_not_ge (show ¬ ENNReal.ofReal (t + Δ) ≤ τ ω from hω₁)⟩
    · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΔ.le)
      have hsub₂ : {ω | ENNReal.ofReal (t + Δ + Δ ^ 2) ≤ τ ω} ⊆ A := fun _ hω ↦
        (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hω
      have hlt : ENNReal.ofReal (t + Δ) < ENNReal.ofReal (t + Δ + Δ ^ 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
      rw [← measureReal_sdiff hsub₂ (hτ measurableSet_Ici)]
      exact measureReal_mono fun _ ⟨hωA, hωB⟩ ↦ ⟨hωA, fun hω₂ ↦ (hωB.trans_lt hlt).not_ge hω₂⟩
  refine (hinter.div tendsto_const_nhds hsurv.ne').congr' (Eventually.of_forall fun Δ ↦ ?_)
  dsimp only [Pi.div_apply]
  have hA_meas : MeasurableSet A := hτ measurableSet_Ici
  rw [cond_apply hA_meas, ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real_def,
    ← Measure.real_def, div_eq_mul_inv, mul_assoc, mul_comm (P.real A)⁻¹]

/-- Two-sided derivative specialization of `tendsto_activationRate_of_hasDerivWithinAt`. -/
theorem tendsto_activationRate_of_hasDerivAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    {t d : ℝ} (ht : 0 ≤ t) (hsurv : 0 < P.real {ω | ENNReal.ofReal t ≤ τ ω})
    (hderiv : HasDerivAt (fun s ↦ P.real {ω | ENNReal.ofReal s ≤ τ ω}) (-d) t) :
    Tendsto
      (fun Δ : ℝ ↦
        Δ⁻¹ * (P[{ω | τ ω ≤ ENNReal.ofReal (t + Δ)} | {ω | ENNReal.ofReal t ≤ τ ω}]).toReal)
      (𝓝[>] 0) (𝓝 (d / P.real {ω | ENNReal.ofReal t ≤ τ ω})) :=
  tendsto_activationRate_of_hasDerivWithinAt hτ ht hsurv hderiv.hasDerivWithinAt

end OptimalKeyNodesAndHazard

/-! ### 2. Mean-field and homogeneity generators with exact Kemeny--Snell strong lumpability -/

section MeanFieldAndHomogeneity

/-- Count $\#\{j < k : z_j = 1\} \in \{0, \ldots, k\}$ of active key nodes in configuration $z$
for $k \le n$. -/
def keyNodeCount {n k : ℕ} (hk : k ≤ n) (z : Fin n → Bool) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ z j = true).card, by
    have hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ z j = true) ⊆
        Finset.univ.image (Fin.castLE hk) := fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      exact Finset.mem_image.mpr ⟨⟨j.1, hj.2.1⟩, Finset.mem_univ _, Fin.ext rfl⟩
    exact Nat.lt_succ_of_le ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (by simp)))⟩

/-- Definitional equality for `keyNodeCount`. -/
theorem keyNodeCount_def {n k : ℕ} (hk : k ≤ n) (z : Fin n → Bool) :
    (keyNodeCount hk z).1 =
      (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ z j = true).card := rfl

@[simp, grind =] theorem val_keyNodeCount {n k : ℕ} (hk : k ≤ n) (z : Fin n → Bool) :
    (keyNodeCount hk z).1 =
      (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ z j = true).card := rfl

/-- Surjectivity of `keyNodeCount hk` onto `Fin (k + 1)` for every $k \le n$. -/
theorem keyNodeCount_surjective {n k : ℕ} (hk : k ≤ n) :
    Function.Surjective (keyNodeCount hk) := fun i ↦ by
  refine ⟨fun j ↦ decide (j.1 < i.1), Fin.ext ?_⟩
  rw [val_keyNodeCount]
  have hi : i.1 ≤ k := Nat.le_of_lt_succ i.isLt
  have hflt : (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ decide (j.1 < i.1) = true) =
      Finset.univ.map ⟨Fin.castLE (hi.trans hk), Fin.castLE_injective (hi.trans hk)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj.2⟩, Fin.ext rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ ⟨m.isLt.trans_le hi, m.isLt⟩⟩
  rw [hflt, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Aggregated state set $S_i = \{z \in \{0, 1\}^n : \#\{j < k : z_j = 1\} = i\}$ of configurations
with exactly $i$ active key nodes. -/
def keyNodeCountSet (n k : ℕ) (i : Fin (k + 1)) : Set (Fin n → Bool) :=
  {z | (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ z j = true).card = i.1}

/-- Definitional equality for `keyNodeCountSet`. -/
theorem keyNodeCountSet_def (n k : ℕ) (i : Fin (k + 1)) :
    keyNodeCountSet n k i =
      {z | (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ z j = true).card = i.1} := rfl

@[simp, grind =] theorem mem_keyNodeCountSet_iff (n k : ℕ) (i : Fin (k + 1)) (z : Fin n → Bool) :
    z ∈ keyNodeCountSet n k i ↔
      (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ z j = true).card = i.1 := Iff.rfl

/-- Fiber characterization $z \in S_i \iff \mathrm{keyNodeCount}(z) = i$ for $k \le n$. -/
theorem mem_keyNodeCountSet_iff_keyNodeCount {n k : ℕ} (hk : k ≤ n) (i : Fin (k + 1))
    (z : Fin n → Bool) : z ∈ keyNodeCountSet n k i ↔ keyNodeCount hk z = i := by
  rw [mem_keyNodeCountSet_iff, Fin.ext_iff, val_keyNodeCount]

/-- The aggregated state sets $S_0, \ldots, S_k$ are pairwise disjoint. -/
theorem pairwiseDisjoint_keyNodeCountSet (n k : ℕ) :
    Set.PairwiseDisjoint (univ : Set (Fin (k + 1))) (keyNodeCountSet n k) :=
  fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hzi hzj ↦ hij (Fin.ext (hzi.symm.trans hzj))

/-- The aggregated state sets $S_0, \ldots, S_k$ partition `Fin n → Bool`. -/
theorem iUnion_keyNodeCountSet (n k : ℕ) :
    (⋃ i : Fin (k + 1), keyNodeCountSet n k i) = univ := by
  ext z; simp only [mem_iUnion, mem_keyNodeCountSet_iff, mem_univ, iff_true]
  have hsub : ((Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ z j = true).image Fin.val) ⊆
      Finset.range k := fun m hm ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.1
  have hle := (Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
    ((Finset.card_le_card hsub).trans (Finset.card_range k).le)
  exact ⟨⟨_, Nat.lt_succ_of_le hle⟩, rfl⟩

/-- The initial all-passive configuration belongs to $S_0$. -/
theorem passiveConfig_mem_keyNodeCountSet_zero (n k : ℕ) :
    passiveConfig n ∈ keyNodeCountSet n k 0 := by simp [keyNodeCountSet_def]

@[simp, grind =] theorem keyNodeCount_passiveConfig {n k : ℕ} (hk : k ≤ n) :
    keyNodeCount hk (passiveConfig n) = 0 :=
  (mem_keyNodeCountSet_iff_keyNodeCount hk 0 _).mp (passiveConfig_mem_keyNodeCountSet_zero n k)

private lemma card_keyIndices {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card = k := by
  have heq : (Finset.univ.filter fun j : Fin n ↦ j.1 < k) =
      Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For $k \le n$, $z \in S_k$ holds if and only if all $k$ key nodes are active. -/
theorem mem_keyNodeCountSet_last_iff {n k : ℕ} (hk : k ≤ n) (z : Fin n → Bool) :
    z ∈ keyNodeCountSet n k (Fin.last k) ↔ ∀ j : Fin n, j.1 < k → z j = true := by
  set K := Finset.univ.filter fun j : Fin n ↦ j.1 < k
  have hflt : (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ z j = true) =
      K.filter (fun j ↦ z j = true) := by ext j; simp [K]
  have hcard : k = K.card := (card_keyIndices hk).symm
  rw [mem_keyNodeCountSet_iff, Fin.val_last, hflt]
  conv_lhs => rw [hcard]
  rw [Finset.card_filter_eq_iff]; simp [K]

/-- Two-state single-node Markov generator with passive-to-active rate `rAct` (`false → true`) and
active-to-passive rate `rDeact` (`true → false`). -/
def nodeMeanFieldGen (rAct rDeact : ℝ) : Matrix Bool Bool ℝ :=
  fun b b' ↦
    match b, b' with
    | false, false => -rAct
    | false, true => rAct
    | true, false => rDeact
    | true, true => -rDeact

/-- Definitional equality for `nodeMeanFieldGen`. -/
theorem nodeMeanFieldGen_def (rAct rDeact : ℝ) (b b' : Bool) :
    nodeMeanFieldGen rAct rDeact b b' =
      match b, b' with
      | false, false => -rAct
      | false, true => rAct
      | true, false => rDeact
      | true, true => -rDeact := rfl

@[simp, grind =] theorem nodeMeanFieldGen_false_false (rAct rDeact : ℝ) :
    nodeMeanFieldGen rAct rDeact false false = -rAct := rfl

@[simp, grind =] theorem nodeMeanFieldGen_false_true (rAct rDeact : ℝ) :
    nodeMeanFieldGen rAct rDeact false true = rAct := rfl

@[simp, grind =] theorem nodeMeanFieldGen_true_false (rAct rDeact : ℝ) :
    nodeMeanFieldGen rAct rDeact true false = rDeact := rfl

@[simp, grind =] theorem nodeMeanFieldGen_true_true (rAct rDeact : ℝ) :
    nodeMeanFieldGen rAct rDeact true true = -rDeact := rfl

/-- Every row of `nodeMeanFieldGen rAct rDeact` sums to `0`. -/
theorem sum_nodeMeanFieldGen_row (rAct rDeact : ℝ) (b : Bool) :
    ∑ b' : Bool, nodeMeanFieldGen rAct rDeact b b' = 0 := by cases b <;> simp

/-- For nonnegative rates, `nodeMeanFieldGen rAct rDeact` is a Markov generator. -/
theorem isMarkovGenerator_nodeMeanFieldGen {rAct rDeact : ℝ} (hAct : 0 ≤ rAct)
    (hDeact : 0 ≤ rDeact) : (nodeMeanFieldGen rAct rDeact).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun b b' hne ↦ ?_, sum_nodeMeanFieldGen_row rAct rDeact⟩
  cases b <;> cases b' <;> simp_all

/-- Independent $n$-node mean-field Markov generator on `Fin n → Bool`. -/
def meanFieldNetworkGen (n : ℕ) (rAct rDeact : ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  productGenerator (fun _ : Fin n ↦ nodeMeanFieldGen rAct rDeact)

/-- Definitional equality for `meanFieldNetworkGen`. -/
theorem meanFieldNetworkGen_def (n : ℕ) (rAct rDeact : ℝ) :
    meanFieldNetworkGen n rAct rDeact =
      productGenerator (fun _ : Fin n ↦ nodeMeanFieldGen rAct rDeact) := rfl

/-- For nonnegative rates, `meanFieldNetworkGen n rAct rDeact` is a Markov generator. -/
theorem isMarkovGenerator_meanFieldNetworkGen (n : ℕ) {rAct rDeact : ℝ} (hAct : 0 ≤ rAct)
    (hDeact : 0 ≤ rDeact) : (meanFieldNetworkGen n rAct rDeact).IsMarkovGenerator :=
  isMarkovGenerator_productGenerator fun _ ↦ isMarkovGenerator_nodeMeanFieldGen hAct hDeact

/-- Under constant rates $\lambda \equiv r_{\mathrm{act}}$ and $\mu \equiv r_{\mathrm{deact}}$,
`meanFieldNetworkGen` agrees with `signalNetworkGenerator` on **every** simple graph $G$. -/
theorem meanFieldNetworkGen_eq_signalNetworkGenerator {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (rAct rDeact : ℝ) :
    meanFieldNetworkGen n rAct rDeact =
      signalNetworkGenerator G (fun _ ↦ rAct) (fun _ ↦ rDeact) := by
  ext x y; rw [meanFieldNetworkGen_def]
  by_cases hxy : x = y
  · subst hxy
    rw [productGenerator_apply_diag, signalNetworkGenerator_diag, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by cases x i <;> simp
  · by_cases hflip : ∃ i : Fin n, y = flipNode x i
    · obtain ⟨i, rfl⟩ := hflip
      rw [flipNode_def, productGenerator_apply_update_ne _ x i (by cases x i <;> decide),
        ← flipNode_def, signalNetworkGenerator_apply_flipNode]
      cases x i <;> simp
    · push Not at hflip
      obtain ⟨i₁, hi₁⟩ : ∃ i : Fin n, x i ≠ y i := Function.ne_iff.mp hxy
      have hex₂ : ∃ i₂ : Fin n, i₁ ≠ i₂ ∧ x i₂ ≠ y i₂ := by
        by_contra hall; push Not at hall; apply hflip i₁; ext j
        by_cases hj : j = i₁
        · subst hj; rw [flipNode_same]; cases hx : x j <;> cases hy : y j <;> simp_all
        · rw [flipNode_of_ne x hj, (hall j (Ne.symm hj)).symm]
      obtain ⟨i₂, h12, hi₂⟩ := hex₂
      rw [productGenerator_apply_of_two_ne _ h12 hi₁ hi₂,
        signalNetworkGenerator_apply_of_forall_ne_flipNode G _ _ hxy hflip]

/-- Birth-death Markov generator on `Fin (k + 1)` governing the aggregated count $i \in
\{0, \ldots, k\}$ of active key nodes with birth rate $(k - i)\, r_{\mathrm{act}}$ and death rate
$i\, r_{\mathrm{deact}}$. -/
def keyNodesGenerator (k : ℕ) (rAct rDeact : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  fun i j ↦
    if i.1 + 1 = j.1 then ((k : ℝ) - i.1) * rAct
    else if 1 ≤ i.1 ∧ j.1 + 1 = i.1 then (i.1 : ℝ) * rDeact
    else if i = j then -(((k : ℝ) - i.1) * rAct + (i.1 : ℝ) * rDeact)
    else 0

/-- Definitional equality for `keyNodesGenerator`. -/
theorem keyNodesGenerator_def (k : ℕ) (rAct rDeact : ℝ) (i j : Fin (k + 1)) :
    keyNodesGenerator k rAct rDeact i j =
      if i.1 + 1 = j.1 then ((k : ℝ) - i.1) * rAct
      else if 1 ≤ i.1 ∧ j.1 + 1 = i.1 then (i.1 : ℝ) * rDeact
      else if i = j then -(((k : ℝ) - i.1) * rAct + (i.1 : ℝ) * rDeact)
      else 0 := rfl

@[simp, grind =] theorem keyNodesGenerator_of_succ {k : ℕ} (rAct rDeact : ℝ) {i j : Fin (k + 1)}
    (hij : i.1 + 1 = j.1) : keyNodesGenerator k rAct rDeact i j = ((k : ℝ) - i.1) * rAct := by
  rw [keyNodesGenerator_def, ite_eq_left hij]

@[simp, grind =] theorem keyNodesGenerator_of_pred {k : ℕ} (rAct rDeact : ℝ) {i j : Fin (k + 1)}
    (hij : j.1 + 1 = i.1) : keyNodesGenerator k rAct rDeact i j = (i.1 : ℝ) * rDeact := by
  rw [keyNodesGenerator_def, ite_eq_right (by omega), ite_eq_left ⟨by omega, hij⟩]

@[simp, grind =] theorem keyNodesGenerator_diag (k : ℕ) (rAct rDeact : ℝ) (i : Fin (k + 1)) :
    keyNodesGenerator k rAct rDeact i i =
      -(((k : ℝ) - i.1) * rAct + (i.1 : ℝ) * rDeact) := by
  rw [keyNodesGenerator_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma keyNodeCount_update_of_ge {n k : ℕ} (hk : k ≤ n) (z : Fin n → Bool)
    {m : Fin n} (hm : k ≤ m.1) (v : Bool) :
    keyNodeCount hk (Function.update z m v) = keyNodeCount hk z := by
  apply Fin.ext; simp only [val_keyNodeCount]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ ↦ by rw [Function.update_of_ne (fun h ↦ by subst h; omega)]

private lemma val_keyNodeCount_update_true_of_false {n k : ℕ} (hk : k ≤ n) (z : Fin n → Bool)
    {m : Fin n} (hmk : m.1 < k) (hzm : z m = false) :
    (keyNodeCount hk (Function.update z m true)).1 = (keyNodeCount hk z).1 + 1 := by
  simp only [val_keyNodeCount]
  set S := Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ z j = true
  have hmS : m ∉ S := by simp [S, hzm]
  have hins : (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ Function.update z m true j = true) =
      insert m S := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S]
    by_cases hjm : j = m
    · subst hjm; simp [hmk]
    · simp [hjm]
  rw [hins, Finset.card_insert_of_notMem hmS]

private lemma val_keyNodeCount_update_false_of_true {n k : ℕ} (hk : k ≤ n) (z : Fin n → Bool)
    {m : Fin n} (hmk : m.1 < k) (hzm : z m = true) :
    (keyNodeCount hk (Function.update z m false)).1 + 1 = (keyNodeCount hk z).1 := by
  have h := val_keyNodeCount_update_true_of_false hk (Function.update z m false) hmk
    (Function.update_self m false z)
  rwa [Function.update_idem, ← hzm, Function.update_eq_self, eq_comm] at h

/-- **Exact Kemeny--Snell generator intertwining**: the $n$-node independent mean-field generator
intertwines with `keyNodesGenerator` along `detKernel (keyNodeCount hk)`. -/
theorem meanFieldNetworkGen_mul_detKernel_keyNodeCount {n k : ℕ} (hk : k ≤ n)
    (rAct rDeact : ℝ) :
    meanFieldNetworkGen n rAct rDeact * detKernel (R := ℝ) (keyNodeCount hk) =
      detKernel (R := ℝ) (keyNodeCount hk) * keyNodesGenerator k rAct rDeact := by
  let M₀ := nodeMeanFieldGen rAct rDeact
  ext z y
  rw [detKernel_mul_apply, Matrix.mul_apply]
  simp only [meanFieldNetworkGen_def, productGenerator_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; simp_rw [sum_liftGenerator_mul]
  set K := Finset.univ.filter fun m : Fin n ↦ m.1 < k
  have hsplit_univ : ∑ m : Fin n,
      ∑ v : Bool, M₀ (z m) v * detKernel (R := ℝ) (keyNodeCount hk) (Function.update z m v) y =
      ∑ m ∈ K, ∑ v : Bool,
        M₀ (z m) v * detKernel (R := ℝ) (keyNodeCount hk) (Function.update z m v) y := by
    symm; refine Finset.sum_subset (Finset.subset_univ K) fun m _ hmK ↦ ?_
    have hmk : k ≤ m.1 := by
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmK; exact hmK
    have hconst (v : Bool) :
        detKernel (R := ℝ) (keyNodeCount hk) (Function.update z m v) y =
          detKernel (R := ℝ) (keyNodeCount hk) z y := by
      rw [detKernel_apply, detKernel_apply, keyNodeCount_update_of_ge hk z hmk v]
    simp_rw [hconst]; rw [← Finset.sum_mul, sum_nodeMeanFieldGen_row, zero_mul]
  rw [hsplit_univ, ← Finset.sum_filter_add_sum_filter_not K (fun m ↦ z m = true)]
  have hcard_act : K.filter (fun m ↦ z m = true) =
      Finset.univ.filter (fun m : Fin n ↦ m.1 < k ∧ z m = true) := by ext m; simp [K]
  have hact_sum : ∑ m ∈ K.filter (fun m ↦ z m = true),
      ∑ v : Bool, M₀ (z m) v * detKernel (R := ℝ) (keyNodeCount hk) (Function.update z m v) y =
      ((keyNodeCount hk z).1 : ℝ) *
        (rDeact * (if 1 ≤ (keyNodeCount hk z).1 ∧ y.1 + 1 = (keyNodeCount hk z).1 then 1 else 0) -
          rDeact * (if keyNodeCount hk z = y then 1 else 0)) := by
    rw [Finset.sum_congr rfl fun m hm ↦ ?_, Finset.sum_const, nsmul_eq_mul, hcard_act,
      ← val_keyNodeCount hk z]
    obtain ⟨hmK, hzm⟩ := Finset.mem_filter.mp hm
    have hdec := val_keyNodeCount_update_false_of_true hk z (Finset.mem_filter.mp hmK).2 hzm
    have hsame : Function.update z m true = z := by rw [← hzm, Function.update_eq_self]
    have hiff : keyNodeCount hk (Function.update z m false) = y ↔
        1 ≤ (keyNodeCount hk z).1 ∧ y.1 + 1 = (keyNodeCount hk z).1 := by rw [Fin.ext_iff]; omega
    simp only [Fintype.sum_bool, hzm, M₀, nodeMeanFieldGen_true_true, nodeMeanFieldGen_true_false,
      hsame, detKernel_apply, hiff, neg_mul]; linarith
  have hpass_sum : ∑ m ∈ K.filter (fun m ↦ ¬ z m = true),
      ∑ v : Bool, M₀ (z m) v * detKernel (R := ℝ) (keyNodeCount hk) (Function.update z m v) y =
      ((k : ℝ) - (keyNodeCount hk z).1) *
        (rAct * (if (keyNodeCount hk z).1 + 1 = y.1 then 1 else 0) -
          rAct * (if keyNodeCount hk z = y then 1 else 0)) := by
    rw [Finset.sum_congr rfl fun m hm ↦ ?_, Finset.sum_const, nsmul_eq_mul]
    · congr 1
      have htot := Finset.card_filter_add_card_filter_not (s := K) (p := fun m ↦ z m = true)
      rw [hcard_act, ← val_keyNodeCount hk z, card_keyIndices hk] at htot
      have hnat : (K.filter (fun m ↦ ¬ z m = true)).card = k - (keyNodeCount hk z).1 := by omega
      rw [hnat, Nat.cast_sub (Nat.le_of_lt_succ (keyNodeCount hk z).isLt)]
    · obtain ⟨hmK, hzm_not⟩ := Finset.mem_filter.mp hm
      have hzm : z m = false := Bool.eq_false_iff.mpr hzm_not
      have hinc := val_keyNodeCount_update_true_of_false hk z (Finset.mem_filter.mp hmK).2 hzm
      have hsame : Function.update z m false = z := by rw [← hzm, Function.update_eq_self]
      have hiff : keyNodeCount hk (Function.update z m true) = y ↔
          (keyNodeCount hk z).1 + 1 = y.1 := by rw [Fin.ext_iff, hinc]
      simp only [Fintype.sum_bool, hzm, M₀, nodeMeanFieldGen_false_true,
        nodeMeanFieldGen_false_false, hsame, detKernel_apply, hiff, neg_mul]; linarith
  rw [hact_sum, hpass_sum]
  by_cases h1 : (keyNodeCount hk z).1 + 1 = y.1
  · have hne : keyNodeCount hk z ≠ y := fun h ↦ by have := congrArg Fin.val h; omega
    rw [keyNodesGenerator_of_succ rAct rDeact h1, ite_eq_left h1, ite_eq_right (by omega),
      ite_eq_right hne]; ring
  · by_cases h2 : 1 ≤ (keyNodeCount hk z).1 ∧ y.1 + 1 = (keyNodeCount hk z).1
    · have hne : keyNodeCount hk z ≠ y := fun h ↦ by have := congrArg Fin.val h; omega
      rw [keyNodesGenerator_of_pred rAct rDeact h2.2, ite_eq_right h1, ite_eq_left h2,
        ite_eq_right hne]; ring
    · by_cases h3 : keyNodeCount hk z = y
      · subst h3; rw [keyNodesGenerator_diag, ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
        ring
      · rw [keyNodesGenerator_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; ring

/-- **Exact Kemeny--Snell strong lumpability** of `meanFieldNetworkGen n rAct rDeact` with respect
to `keyNodeCount hk`. -/
theorem isStronglyLumpable_meanFieldNetworkGen {n k : ℕ} (hk : k ≤ n) (rAct rDeact : ℝ) :
    IsStronglyLumpable (meanFieldNetworkGen n rAct rDeact) (keyNodeCount hk) :=
  (isStronglyLumpable_iff_exists_intertwine _ _).mpr
    ⟨keyNodesGenerator k rAct rDeact, meanFieldNetworkGen_mul_detKernel_keyNodeCount hk rAct rDeact⟩

/-- **Exact lumped generator identity**: lumping `meanFieldNetworkGen n rAct rDeact` along
`keyNodeCount hk` yields `keyNodesGenerator k rAct rDeact`. -/
theorem lumpedMatrix_meanFieldNetworkGen {n k : ℕ} (hk : k ≤ n) (rAct rDeact : ℝ)
    (hφ : Function.Surjective (keyNodeCount hk) := keyNodeCount_surjective hk) :
    lumpedMatrix (meanFieldNetworkGen n rAct rDeact) (keyNodeCount hk) hφ =
      keyNodesGenerator k rAct rDeact :=
  lumpedMatrix_eq_of_intertwine hφ (meanFieldNetworkGen_mul_detKernel_keyNodeCount hk rAct rDeact)

/-- For nonnegative rates, `keyNodesGenerator k rAct rDeact` is a Markov generator on `Fin (k + 1)`.
-/
theorem isMarkovGenerator_keyNodesGenerator (k : ℕ) {rAct rDeact : ℝ} (hAct : 0 ≤ rAct)
    (hDeact : 0 ≤ rDeact) : (keyNodesGenerator k rAct rDeact).IsMarkovGenerator := by
  rw [← lumpedMatrix_meanFieldNetworkGen (le_rfl : k ≤ k) rAct rDeact]
  exact isMarkovGenerator_lumpedMatrix (isMarkovGenerator_meanFieldNetworkGen k hAct hDeact)
    (keyNodeCount le_rfl) (keyNodeCount_surjective le_rfl)

/-- Every row of `keyNodesGenerator k rAct rDeact` sums to `0`. -/
theorem sum_keyNodesGenerator_row (k : ℕ) (rAct rDeact : ℝ) (i : Fin (k + 1)) :
    ∑ j : Fin (k + 1), keyNodesGenerator k rAct rDeact i j = 0 := by
  obtain ⟨z, rfl⟩ := keyNodeCount_surjective (le_rfl : k ≤ k) i
  have h := congr_fun (congrArg (· *ᵥ fun _ : Fin (k + 1) ↦ (1 : ℝ))
    (meanFieldNetworkGen_mul_detKernel_keyNodeCount (le_rfl : k ≤ k) rAct rDeact)) z
  have hdet : detKernel (R := ℝ) (keyNodeCount (le_rfl : k ≤ k)) *ᵥ (fun _ ↦ (1 : ℝ)) =
      fun _ ↦ (1 : ℝ) := by ext x; simp [Matrix.mulVec, dotProduct, detKernel_apply]
  have hrow : meanFieldNetworkGen k rAct rDeact *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext x
    simp only [Matrix.mulVec, dotProduct, mul_one, meanFieldNetworkGen_def, productGenerator_apply]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm := sum_liftGenerator_mul m (nodeMeanFieldGen rAct rDeact) x (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at hm; rw [hm, sum_nodeMeanFieldGen_row]
  rw [← Matrix.mulVec_mulVec, hdet, hrow, Pi.zero_apply, ← Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec, dotProduct, detKernel_mul_apply] using h.symm

end MeanFieldAndHomogeneity

end Papers.arxiv_2505_21350
