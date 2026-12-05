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

public import PaperLib.Probability.MarkovProcess.AbsorbedHitting
public import Papers.arxiv_2505_21350.KeyNodesLyapunov
public import Papers.arxiv_2505_21350.TriggerAndLumping

/-!
# Stochastic Key-Node Process, Expected Hitting Time, and Activation Hazard Rate

Time-inhomogeneous mean-field and lumped key-node generators, timewise Kemeny--Snell strong
lumpability, canonical Poisson-uniformized jump-chain realization, exact expected hitting time
$\mathbb{E}[\tau_k] = \int_0^\infty (1 - p_k(t))\,\mathrm{d}t < \infty$, pre-trigger conditional
probability formula, and right-hand activation hazard rate $m_k(t)$ from Sections 2.3 and
3.2--3.3 of Heidergott, den Hollander, Lindner, and Parvaneh (`arXiv:2505.21350`):
1. **Time-inhomogeneous generators & timewise strong lumpability**: `meanFieldTimeGen`,
   `keyNodesTimeGen`, `meanFieldTimeGen_mul_detKernel_keyNodeCount`,
   `isStronglyLumpable_meanFieldTimeGen`, `lumpedMatrix_meanFieldTimeGen`,
   `absorbedGenerator_keyNodesTimeGen_eq`, and `keyNodesDepartureBound`.
2. **Canonical jump-chain realization & hitting time (`\label{th:tauk}`, `\eqref{tauk}`)**:
   `keyNodesChain`, `keyNodesChainHittingTime`, `keyNodesTriggerTime_eq_jumpHittingTime`,
   `lintegral_keyNodesChainHittingTime_eq`, `lintegral_keyNodesChainHittingTime_lt_top`, and
   `toReal_lintegral_keyNodesChainHittingTime_eq`.
3. **Pre-trigger conditional distribution and activation hazard (`\label{lem:mt}`,
`\eqref{eq:GMlaw}`)**: `tendsto_keyNodesChain_hazard_cond`,
   `cond_toReal_keyNodesChain_eq`, and `tendsto_keyNodesChain_hazard_formula`.

## Main declarations

* `Papers.arxiv_2505_21350.meanFieldTimeGen`,
  `Papers.arxiv_2505_21350.keyNodesTimeGen`,
  `Papers.arxiv_2505_21350.meanFieldTimeGen_mul_detKernel_keyNodeCount`,
  `Papers.arxiv_2505_21350.isStronglyLumpable_meanFieldTimeGen`,
  `Papers.arxiv_2505_21350.lumpedMatrix_meanFieldTimeGen`,
  `Papers.arxiv_2505_21350.absorbedGenerator_keyNodesTimeGen_eq`,
  `Papers.arxiv_2505_21350.keyNodesDepartureBound`,
  `Papers.arxiv_2505_21350.departureRate_keyNodesTimeGen_le`.
* `Papers.arxiv_2505_21350.keyNodesChain`,
  `Papers.arxiv_2505_21350.keyNodesChainHittingTime`,
  `Papers.arxiv_2505_21350.keyNodesTriggerTime_eq_jumpHittingTime`,
  `Papers.arxiv_2505_21350.lintegral_keyNodesChainHittingTime_eq`,
  `Papers.arxiv_2505_21350.lintegral_keyNodesChainHittingTime_lt_top`,
  `Papers.arxiv_2505_21350.toReal_lintegral_keyNodesChainHittingTime_eq`.
* `Papers.arxiv_2505_21350.tendsto_keyNodesChain_hazard_cond`,
  `Papers.arxiv_2505_21350.cond_toReal_keyNodesChain_eq`,
  `Papers.arxiv_2505_21350.tendsto_keyNodesChain_hazard_formula`.

## Source correspondence

`Signal_network.tex` (`arXiv:2505.21350`):
* `\label{ss.H}` (Section 2.3): `meanFieldTimeGen`, `keyNodesTimeGen`,
  `meanFieldTimeGen_mul_detKernel_keyNodeCount`, `isStronglyLumpable_meanFieldTimeGen`,
  `lumpedMatrix_meanFieldTimeGen`.
* `\label{th:tauk}`, `\eqref{tauk}` (Section 3.2): `absorbedGenerator_keyNodesTimeGen_eq`,
  `keyNodesChain`, `keyNodesChainHittingTime`, `keyNodesTriggerTime_eq_jumpHittingTime`,
  `lintegral_keyNodesChainHittingTime_eq`, `lintegral_keyNodesChainHittingTime_lt_top`,
  `toReal_lintegral_keyNodesChainHittingTime_eq`.
* `\label{lem:mt}` (Section 3.3): `tendsto_keyNodesChain_hazard_cond`.
* `\label{lem:a2}` (Section 3.3): `cond_toReal_keyNodesChain_eq`.
* `\label{th:Glaw}`, `\eqref{eq:GMlaw}` (Section 3.3): `tendsto_keyNodesChain_hazard_formula`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2505_21350

section TimeInhomogeneousGenerators

/-- Time-inhomogeneous $2^n \times 2^n$ mean-field network generator at time `t`, driven by
`activationFraction lam mu (max t 0)`. -/
noncomputable def meanFieldTimeGen (n : ℕ) (lam mu : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  let a := activationFraction lam mu (max t 0)
  meanFieldNetworkGen n (lam a) (mu a)

/-- Definitional equality for `meanFieldTimeGen`. -/
theorem meanFieldTimeGen_def (n : ℕ) (lam mu : ℝ → ℝ) (t : ℝ) :
    meanFieldTimeGen n lam mu t =
      let a := activationFraction lam mu (max t 0)
      meanFieldNetworkGen n (lam a) (mu a) := rfl

/-- Time-inhomogeneous $(k + 1) \times (k + 1)$ lumped key-node generator $Q(t)$ at time `t`,
driven by `activationFraction lam mu (max t 0)`. -/
noncomputable def keyNodesTimeGen (k : ℕ) (lam mu : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let a := activationFraction lam mu (max t 0)
  keyNodesGenerator k (lam a) (mu a)

/-- Definitional equality for `keyNodesTimeGen`. -/
theorem keyNodesTimeGen_def (k : ℕ) (lam mu : ℝ → ℝ) (t : ℝ) :
    keyNodesTimeGen k lam mu t =
      let a := activationFraction lam mu (max t 0)
      keyNodesGenerator k (lam a) (mu a) := rfl

/-- Timewise Kemeny--Snell intertwining between `meanFieldTimeGen` and `keyNodesTimeGen`. -/
theorem meanFieldTimeGen_mul_detKernel_keyNodeCount {n k : ℕ} (hk : k ≤ n) (lam mu : ℝ → ℝ)
    (t : ℝ) :
    meanFieldTimeGen n lam mu t * detKernel (R := ℝ) (keyNodeCount hk) =
      detKernel (R := ℝ) (keyNodeCount hk) * keyNodesTimeGen k lam mu t :=
  meanFieldNetworkGen_mul_detKernel_keyNodeCount hk _ _

/-- Timewise Kemeny--Snell strong lumpability of `meanFieldTimeGen` along `keyNodeCount hk`. -/
theorem isStronglyLumpable_meanFieldTimeGen {n k : ℕ} (hk : k ≤ n) (lam mu : ℝ → ℝ) (t : ℝ) :
    IsStronglyLumpable (meanFieldTimeGen n lam mu t) (keyNodeCount hk) :=
  isStronglyLumpable_meanFieldNetworkGen hk _ _

/-- Exact lumped generator identity at every time `t`. -/
theorem lumpedMatrix_meanFieldTimeGen {n k : ℕ} (hk : k ≤ n) (lam mu : ℝ → ℝ) (t : ℝ)
    (hφ : Function.Surjective (keyNodeCount hk) := keyNodeCount_surjective hk) :
    lumpedMatrix (meanFieldTimeGen n lam mu t) (keyNodeCount hk) hφ =
      keyNodesTimeGen k lam mu t :=
  lumpedMatrix_meanFieldNetworkGen hk _ _ hφ

/-- Absorbing the top state `Fin.last k` in `keyNodesTimeGen k lam mu` yields
`absorbedKeyNodesGen k lam mu` identically on `ℝ`. -/
theorem absorbedGenerator_keyNodesTimeGen_eq (k : ℕ) (lam mu : ℝ → ℝ) :
    Matrix.absorbedGenerator ({Fin.last k} : Set (Fin (k + 1))) (keyNodesTimeGen k lam mu) =
      absorbedKeyNodesGen k lam mu := by
  ext t i j
  rw [Matrix.absorbedGenerator_apply]
  by_cases hi : i = Fin.last k
  · have hik : i.1 = k := by rw [hi]; exact Fin.val_last k
    have hmem : i ∈ ({Fin.last k} : Set (Fin (k + 1))) := hi
    simp [hmem, absorbedKeyNodesGen_def, hik]
  · have hik : i.1 ≠ k := fun h ↦ hi (Fin.ext (h.trans (Fin.val_last k).symm))
    have hmem : i ∉ ({Fin.last k} : Set (Fin (k + 1))) := hi
    simp [hmem, keyNodesTimeGen_def, keyNodesGenerator_def, absorbedKeyNodesGen_def, hik,
      Nat.cast_sub (Nat.le_of_lt_succ i.2)]

/-- Global continuity of `keyNodesTimeGen k lam mu` on `ℝ`. -/
theorem continuous_keyNodesTimeGen {k : ℕ} {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) :
    Continuous (keyNodesTimeGen k lam mu) := by
  have ha_cont : Continuous fun t : ℝ ↦ activationFraction lam mu (max t 0) :=
    (continuousOn_activationFraction hlam hmu hnonneg).comp_continuous
      (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have hlam_cont := hlam.continuousOn.comp_continuous ha_cont fun t ↦
    activationFraction_mem_Icc hlam hmu hnonneg (le_max_right t 0)
  have hmu_cont := hmu.continuousOn.comp_continuous ha_cont fun t ↦
    activationFraction_mem_Icc hlam hmu hnonneg (le_max_right t 0)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [keyNodesTimeGen_def, keyNodesGenerator_def]
  split_ifs
  · exact continuous_const.mul hlam_cont
  · exact continuous_const.mul hmu_cont
  · exact ((continuous_const.mul hlam_cont).add (continuous_const.mul hmu_cont)).neg
  · exact continuous_const

/-- Local integrability of `keyNodesTimeGen k lam mu` on `[0, ∞)`. -/
theorem isLocallyIntegrableGenerator_keyNodesTimeGen {k : ℕ} {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) :
    Matrix.IsLocallyIntegrableGenerator (keyNodesTimeGen k lam mu) := by
  have hcont := continuous_keyNodesTimeGen (k := k) hlam hmu hnonneg
  refine ⟨hcont.measurable, fun t _ ↦ ?_,
    fun T _ ↦ (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_apply_apply i j).comp hcont).continuousOn.integrableOn_Icc⟩
  have hr := hnonneg _ (activationFraction_mem_Icc hlam hmu hnonneg (le_max_right t 0))
  exact isMarkovGenerator_keyNodesGenerator k hr.1 hr.2

/-- Explicit positive uniform upper bound on the departure rates of `keyNodesTimeGen k lam mu t`
for all `t ≥ 0`. -/
noncomputable def keyNodesDepartureBound (k : ℕ) (lam mu : ℝ → ℝ) (L_lam L_mu : ℝ≥0) : ℝ :=
  (k : ℝ) * (|lam 0| + (L_lam : ℝ) + |mu 0| + (L_mu : ℝ)) + 1

/-- Strict positivity of `keyNodesDepartureBound`. -/
theorem keyNodesDepartureBound_pos (k : ℕ) (lam mu : ℝ → ℝ) (L_lam L_mu : ℝ≥0) :
    0 < keyNodesDepartureBound k lam mu L_lam L_mu := by
  dsimp only [keyNodesDepartureBound]; positivity

/-- Uniform departure-rate bound for `keyNodesTimeGen k lam mu t` across all `t ≥ 0` and
`i : Fin (k + 1)`. -/
theorem departureRate_keyNodesTimeGen_le {k : ℕ} {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin (k + 1)) :
    Matrix.departureRate (keyNodesTimeGen k lam mu t) i ≤
      keyNodesDepartureBound k lam mu L_lam L_mu := by
  have hmax : max t 0 = t := max_eq_left ht
  have ha := activationFraction_mem_Icc hlam hmu hnonneg ht
  have hr := hnonneg _ ha
  have hbound_fn (f : ℝ → ℝ) (Lf : ℝ≥0) (hf : LipschitzOnWith Lf f (Icc 0 1))
      (hf0 : 0 ≤ f (activationFraction lam mu t)) :
      f (activationFraction lam mu t) ≤ |f 0| + (Lf : ℝ) := by
    have hd := hf.dist_le_mul (activationFraction lam mu t) ha 0 (by simp)
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have ha1 : |activationFraction lam mu t| ≤ 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
    have habs : |f (activationFraction lam mu t)| ≤ |f 0| + (Lf : ℝ) := by
      calc |f (activationFraction lam mu t)|
        _ = |(f (activationFraction lam mu t) - f 0) + f 0| := by ring_nf
        _ ≤ |f (activationFraction lam mu t) - f 0| + |f 0| := abs_add_le _ _
        _ ≤ (Lf : ℝ) * |activationFraction lam mu t| + |f 0| := by linarith
        _ ≤ (Lf : ℝ) * 1 + |f 0| := by gcongr
        _ = |f 0| + (Lf : ℝ) := by ring
    exact (le_abs_self _).trans habs
  have hlam_le := hbound_fn lam L_lam hlam hr.1
  have hmu_le := hbound_fn mu L_mu hmu hr.2
  have hmg := isMarkovGenerator_keyNodesGenerator k hr.1 hr.2
  rw [keyNodesTimeGen_def, hmax, hmg.departureRate_eq_neg_diag i, keyNodesGenerator_diag]
  have hik : (i.1 : ℝ) ≤ k := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)
  have hsub_le : ((k : ℝ) - i.1) ≤ k := by linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)]
  have h1 : ((k : ℝ) - i.1) * lam (activationFraction lam mu t) ≤
      (k : ℝ) * (|lam 0| + (L_lam : ℝ)) :=
    mul_le_mul hsub_le hlam_le hr.1 (Nat.cast_nonneg k)
  have h2 : (i.1 : ℝ) * mu (activationFraction lam mu t) ≤ (k : ℝ) * (|mu 0| + (L_mu : ℝ)) :=
    mul_le_mul hik hmu_le hr.2 (Nat.cast_nonneg k)
  dsimp only [keyNodesDepartureBound]; linarith

end TimeInhomogeneousGenerators

/-! ### 2. Canonical key-nodes jump chain, expected hitting time, and hazard rate -/

section CanonicalKeyNodesChain

/-- Canonical Poisson-uniformized inhomogeneous jump-chain realization on `Fin (k + 1)`
representing the aggregated active key-node count process starting from `0` active key nodes. -/
noncomputable def keyNodesChain (k : ℕ) (lam mu : ℝ → ℝ) (Λ : ℝ) :
    ℝ → JumpChainSample → Fin (k + 1) :=
  inhomogeneousJumpChain (keyNodesTimeGen k lam mu) Λ 0

/-- Definitional equality for `keyNodesChain`. -/
theorem keyNodesChain_def (k : ℕ) (lam mu : ℝ → ℝ) (Λ : ℝ) :
    keyNodesChain k lam mu Λ = inhomogeneousJumpChain (keyNodesTimeGen k lam mu) Λ 0 := rfl

/-- First hitting time $\tau_k = \inf\{t \ge 0 : X_t = k\}$ of the all-active key-node state
`Fin.last k` for the canonical key-nodes jump chain. -/
noncomputable def keyNodesChainHittingTime (k : ℕ) (lam mu : ℝ → ℝ) (Λ : ℝ) :
    JumpChainSample → ℝ≥0∞ :=
  jumpHittingTime ({Fin.last k} : Set (Fin (k + 1))) (keyNodesChain k lam mu Λ)

/-- Definitional equality for `keyNodesChainHittingTime`. -/
theorem keyNodesChainHittingTime_def (k : ℕ) (lam mu : ℝ → ℝ) (Λ : ℝ) :
    keyNodesChainHittingTime k lam mu Λ =
      jumpHittingTime ({Fin.last k} : Set (Fin (k + 1))) (keyNodesChain k lam mu Λ) := rfl

/-- Exact bridge between full-network `keyNodesTriggerTime k Z` and `jumpHittingTime` of the
lumped count process `t ↦ keyNodeCount hk (Z t ω)` on any full-network trajectory `Z`. -/
theorem keyNodesTriggerTime_eq_jumpHittingTime {Ω : Type*} {n k : ℕ} (hk : k ≤ n)
    (Z : ℝ → Ω → (Fin n → Bool)) (ω : Ω) :
    keyNodesTriggerTime k Z ω =
      jumpHittingTime ({Fin.last k} : Set (Fin (k + 1)))
        (fun t ω' ↦ keyNodeCount hk (Z t ω')) ω := by
  rw [keyNodesTriggerTime_apply, jumpHittingTime_def]
  have hiff (t : ℝ≥0) : (∀ j : Fin n, j.1 < k → Z (t : ℝ) ω j = true) ↔
      keyNodeCount hk (Z (t : ℝ) ω) ∈ ({Fin.last k} : Set (Fin (k + 1))) := by
    rw [mem_singleton_iff, ← mem_keyNodeCountSet_iff_keyNodeCount hk,
      mem_keyNodeCountSet_last_iff hk]
  exact le_antisymm
    (le_iInf fun ⟨t, ht⟩ ↦ iInf_le_of_le ⟨t, (hiff t).mpr ht⟩ le_rfl)
    (le_iInf fun ⟨t, ht⟩ ↦ iInf_le_of_le ⟨t, (hiff t).mp ht⟩ le_rfl)

private lemma zero_notMem_singleton_last {k : ℕ} (hk : 1 ≤ k) :
    (0 : Fin (k + 1)) ∉ ({Fin.last k} : Set (Fin (k + 1))) := by
  rw [mem_singleton_iff]; intro h; have := congrArg Fin.val h; simp at this; omega

/-- **Expected hitting time identity (`\label{th:tauk}`, `\eqref{tauk}`)**: for `k ≥ 1`, the
extended expected first activation time $\int^- \tau_k\,\mathrm{d}\mathbb{P}_\Lambda$ equals
$\int_{(0, \infty)} (1 - p_k(t))\,\mathrm{d}t$. -/
theorem lintegral_keyNodesChainHittingTime_eq {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (keyNodesTimeGen k lam mu t) i ≤ Λ) :
    ∫⁻ ω, keyNodesChainHittingTime k lam mu Λ ω ∂jumpChainMeasure Λ =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (1 - keyNodesAbsorbedProb k lam mu t (Fin.last k)) := by
  have ha := isLocallyIntegrableGenerator_keyNodesTimeGen (k := k) hlam hmu hnonneg
  rw [keyNodesChainHittingTime_def, keyNodesChain_def,
    lintegral_jumpHittingTime_eq_setLIntegral ({Fin.last k}) ha hΛ hbdd
      (zero_notMem_singleton_last hk)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hfilter : Finset.univ.filter (· ∈ ({Fin.last k} : Set (Fin (k + 1)))) = {Fin.last k} := by
    ext j; simp
  rw [hfilter, Finset.sum_singleton, absorbedGenerator_keyNodesTimeGen_eq,
    keyNodesAbsorbedProb_def]

/-- **Finiteness of expected key-node hitting time**: whenever `λ > 0` on `[0, 1]`,
$\int^- \tau_k\,\mathrm{d}\mathbb{P}_\Lambda < \infty$. -/
theorem lintegral_keyNodesChainHittingTime_lt_top {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hlam_pos : ∀ a ∈ Icc 0 1, 0 < lam a) (hmu_nonneg : ∀ a ∈ Icc 0 1, 0 ≤ mu a)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (keyNodesTimeGen k lam mu t) i ≤ Λ) :
    ∫⁻ ω, keyNodesChainHittingTime k lam mu Λ ω ∂jumpChainMeasure Λ < ⊤ := by
  have hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a := fun a ha ↦
    ⟨(hlam_pos a ha).le, hmu_nonneg a ha⟩
  rw [lintegral_keyNodesChainHittingTime_eq hk hlam hmu hnonneg hΛ hbdd]
  exact (integrableOn_one_sub_keyNodesAbsorbedProb_last hk hlam hmu hlam_pos
    hmu_nonneg).lintegral_lt_top

/-- **Real-valued expected hitting time formula (`\label{th:tauk}`, `\eqref{tauk}`)**:
for `k ≥ 1` and `λ > 0` on `[0, 1]`,
$\mathbb{E}_\Lambda[\tau_k] = \int_{(0, \infty)} (1 - p_k(t))\,\mathrm{d}t$. -/
theorem toReal_lintegral_keyNodesChainHittingTime_eq {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hlam_pos : ∀ a ∈ Icc 0 1, 0 < lam a) (hmu_nonneg : ∀ a ∈ Icc 0 1, 0 ≤ mu a)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (keyNodesTimeGen k lam mu t) i ≤ Λ) :
    (∫⁻ ω, keyNodesChainHittingTime k lam mu Λ ω ∂jumpChainMeasure Λ).toReal =
      ∫ t in Ioi (0 : ℝ), (1 - keyNodesAbsorbedProb k lam mu t (Fin.last k)) := by
  have hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a := fun a ha ↦
    ⟨(hlam_pos a ha).le, hmu_nonneg a ha⟩
  have hint := integrableOn_one_sub_keyNodesAbsorbedProb_last hk hlam hmu hlam_pos hmu_nonneg
  rw [lintegral_keyNodesChainHittingTime_eq hk hlam hmu hnonneg hΛ hbdd]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦
      1 - keyNodesAbsorbedProb k lam mu t (Fin.last k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (one_sub_keyNodesAbsorbedProb_last_pos hk hlam hmu hnonneg ht.le).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    (one_sub_keyNodesAbsorbedProb_last_pos hk hlam hmu hnonneg ht.le).le

private lemma exit_rate_sum_keyNodesTimeGen {k : ℕ} (hk : 1 ≤ k) (lam mu : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ j ∈ Finset.univ.filter (· ∉ ({Fin.last k} : Set (Fin (k + 1)))),
      ∑ a ∈ Finset.univ.filter (· ∈ ({Fin.last k} : Set (Fin (k + 1)))),
        Matrix.markovEvolution
          (Matrix.absorbedGenerator ({Fin.last k}) (keyNodesTimeGen k lam mu)) 0 t 0 j *
        keyNodesTimeGen k lam mu t j a) =
      keyNodesAbsorbedProb k lam mu t ⟨k - 1, by omega⟩ * lam (activationFraction lam mu t) := by
  have hfa : Finset.univ.filter (· ∈ ({Fin.last k} : Set (Fin (k + 1)))) = {Fin.last k} := by
    ext j; simp
  rw [hfa]
  simp only [Finset.sum_singleton, absorbedGenerator_keyNodesTimeGen_eq, keyNodesAbsorbedProb_def]
  let jPred : Fin (k + 1) := ⟨k - 1, by omega⟩
  have hjPred_mem : jPred ∈ Finset.univ.filter (· ∉ ({Fin.last k} : Set (Fin (k + 1)))) := by
    simp only [Finset.mem_filter, Finset.mem_univ, mem_singleton_iff, true_and, jPred]
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [Finset.sum_eq_single jPred]
  · have hup : jPred.1 + 1 = (Fin.last k).1 := by simp [jPred]; omega
    rw [keyNodesTimeGen_def, max_eq_left ht, keyNodesGenerator_of_succ _ _ hup]
    have hsub : ((k - jPred.1 : ℕ) : ℝ) = 1 := by dsimp [jPred]; norm_cast; omega
    have hsub' : (k : ℝ) - (jPred.1 : ℝ) = 1 := by
      rw [← Nat.cast_sub (by dsimp [jPred]; omega)]; exact hsub
    rw [hsub', one_mul]
  · intro j hj hne
    have hjk : j ≠ Fin.last k := by
      simpa only [Finset.mem_filter, Finset.mem_univ, mem_singleton_iff, true_and] using hj
    have hup : ¬ (j.1 + 1 = (Fin.last k).1) := by
      rw [Fin.val_last]; intro h; apply hne; ext; dsimp [jPred]; omega
    have hdn : ¬ (1 ≤ j.1 ∧ (Fin.last k).1 + 1 = j.1) := by
      rw [Fin.val_last]; have := j.2; omega
    have hq0 : keyNodesTimeGen k lam mu t j (Fin.last k) = 0 := by
      rw [keyNodesTimeGen_def, keyNodesGenerator_def, ite_eq_right hup, ite_eq_right hdn,
        ite_eq_right hjk]
    rw [hq0, mul_zero]
  · intro h; exact absurd hjPred_mem h

/-- **Pre-trigger conditional state probability**: conditional on not having
activated all $k$ key nodes on $[0, t]$, the probability of being in $S_{k-1}$ at time $t$ is
$p_{k-1}(t) / (1 - p_k(t))$. -/
theorem cond_toReal_keyNodesChain_eq {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (keyNodesTimeGen k lam mu t) i ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    ((jumpChainMeasure Λ)[|{ω | ∀ u ∈ Icc 0 t,
        keyNodesChain k lam mu Λ u ω ≠ Fin.last k}]).real
      {ω | keyNodesChain k lam mu Λ t ω = ⟨k - 1, by omega⟩} =
      keyNodesAbsorbedProb k lam mu t ⟨k - 1, by omega⟩ /
        (1 - keyNodesAbsorbedProb k lam mu t (Fin.last k)) := by
  have ha := isLocallyIntegrableGenerator_keyNodesTimeGen (k := k) hlam hmu hnonneg
  have hjPred : (⟨k - 1, by omega⟩ : Fin (k + 1)) ∉ ({Fin.last k} : Set (Fin (k + 1))) := by
    rw [mem_singleton_iff]; intro h; have := congrArg Fin.val h; simp at this; omega
  have hcond := cond_toReal_inhomogeneousJumpChain_eq_of_notMem ({Fin.last k}) ha hΛ hbdd
    (zero_notMem_singleton_last hk) hjPred ht
  have hfa : Finset.univ.filter (· ∈ ({Fin.last k} : Set (Fin (k + 1)))) = {Fin.last k} := by
    ext j; simp
  rw [hfa, Finset.sum_singleton, absorbedGenerator_keyNodesTimeGen_eq,
    ← keyNodesAbsorbedProb_def, ← keyNodesAbsorbedProb_def] at hcond
  simpa only [keyNodesChain_def, mem_singleton_iff] using hcond

/-- **Activation hazard rate in terms of pre-trigger probability**: for `k ≥ 1`
and `t ≥ 0`,
$\lim_{\Delta \downarrow 0} \Delta^{-1}\mathbb{P}_\Lambda(\tau_k \le t + \Delta \mid \tau_k \ge t)
= \lambda(\hat{a}(t))\,\mathbb{P}_\Lambda(X_t = k - 1 \mid \forall u \in [0, t], X_u \ne k)$. -/
theorem tendsto_keyNodesChain_hazard_cond {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (keyNodesTimeGen k lam mu t) i ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun Δ : ℝ ↦ Δ⁻¹ *
        ((jumpChainMeasure Λ)[{ω | keyNodesChainHittingTime k lam mu Λ ω ≤
            ENNReal.ofReal (t + Δ)} |
          {ω | ENNReal.ofReal t ≤ keyNodesChainHittingTime k lam mu Λ ω}]).toReal)
      (𝓝[>] 0)
      (𝓝 (lam (activationFraction lam mu t) *
        ((jumpChainMeasure Λ)[|{ω | ∀ u ∈ Icc 0 t,
            keyNodesChain k lam mu Λ u ω ≠ Fin.last k}]).real
          {ω | keyNodesChain k lam mu Λ t ω = ⟨k - 1, by omega⟩})) := by
  have ha := isLocallyIntegrableGenerator_keyNodesTimeGen (k := k) hlam hmu hnonneg
  have hQt : ContinuousAt (keyNodesTimeGen k lam mu) t :=
    (continuous_keyNodesTimeGen hlam hmu hnonneg).continuousAt
  have hlim := tendsto_cond_hazard_jumpHittingTime ({Fin.last k}) ha hΛ hbdd
    (zero_notMem_singleton_last hk) ht hQt
  have hfa : Finset.univ.filter (· ∈ ({Fin.last k} : Set (Fin (k + 1)))) = {Fin.last k} := by
    ext j; simp
  have hrat :
      keyNodesAbsorbedProb k lam mu t ⟨k - 1, by omega⟩ * lam (activationFraction lam mu t) /
        (1 - keyNodesAbsorbedProb k lam mu t (Fin.last k)) =
      lam (activationFraction lam mu t) *
        (keyNodesAbsorbedProb k lam mu t ⟨k - 1, by omega⟩ /
          (1 - keyNodesAbsorbedProb k lam mu t (Fin.last k))) := by ring
  rw [exit_rate_sum_keyNodesTimeGen hk lam mu ht, hfa, Finset.sum_singleton,
    absorbedGenerator_keyNodesTimeGen_eq, ← keyNodesAbsorbedProb_def, hrat] at hlim
  rw [cond_toReal_keyNodesChain_eq hk hlam hmu hnonneg hΛ hbdd ht]
  simpa only [keyNodesChainHittingTime_def, keyNodesChain_def] using hlim

/-- **Closed-form activation hazard rate (`\label{th:Glaw}`, `\eqref{eq:GMlaw}`)**: for `k ≥ 1`
and `t ≥ 0`,
$\lim_{\Delta \downarrow 0} \Delta^{-1}\mathbb{P}_\Lambda(\tau_k \le t + \Delta \mid \tau_k \ge t)
= \lambda(\hat{a}(t))\,\frac{p_{k-1}(t)}{1 - p_k(t)}$. -/
theorem tendsto_keyNodesChain_hazard_formula {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (keyNodesTimeGen k lam mu t) i ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun Δ : ℝ ↦ Δ⁻¹ *
        ((jumpChainMeasure Λ)[{ω | keyNodesChainHittingTime k lam mu Λ ω ≤
            ENNReal.ofReal (t + Δ)} |
          {ω | ENNReal.ofReal t ≤ keyNodesChainHittingTime k lam mu Λ ω}]).toReal)
      (𝓝[>] 0)
      (𝓝 (lam (activationFraction lam mu t) *
        (keyNodesAbsorbedProb k lam mu t ⟨k - 1, by omega⟩ /
          (1 - keyNodesAbsorbedProb k lam mu t (Fin.last k))))) := by
  have h1 := tendsto_keyNodesChain_hazard_cond hk hlam hmu hnonneg hΛ hbdd ht
  rwa [cond_toReal_keyNodesChain_eq hk hlam hmu hnonneg hΛ hbdd ht] at h1

end CanonicalKeyNodesChain

end Papers.arxiv_2505_21350
