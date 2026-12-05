module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Mingzhe Chen, Shuangyang Li,
   Giuseppe Caire, "On Secrecy Capacity of Binary Beampointing Channels with Block Memory and
   Feedback", arXiv:2508.20980 (v1), https://arxiv.org/abs/2508.20980. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20980.Defs
public import Papers.arxiv_2508_20980.Converse
public import Papers.arxiv_2508_20980.MainCapacity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Beampointing Secrecy Capacity Outer Bound (`thm:upper`) and Main-Channel Identity

Formalizes Lemma 2, the
main-channel bound, and the Theorem 1 secrecy outer bound of `arXiv:2508.20980v1`:
- `mainChannelCapacity_eq_mainInfoCapacity` and `secrecyCapacity_le_mainChannelCapacity`;
- greedy DP value `dpGreedyValue`, `outerBoundTerm` match, and `dp_outerBound_step_and_induction`;
- zero-feedback trajectory Jensen bound (`blockLegitEntropy_le_outerBound` to
  `secrecyCapacity_le_outerBound`).
-/

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2508_20980

public section

/-! ### Lemma 2 (`lemma:BBP-peak-capacity`, `eq:BBP-capacity`) and `eq:RelessC` -/

/-- **Lemma 2**: operational main
BBP channel capacity equals the single-block causal mutual-information supremum. -/
theorem mainChannelCapacity_eq_mainInfoCapacity {K L : ℕ} {B : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hB : 0 ≤ B) :
    mainChannelCapacity K L B = mainInfoCapacity K L B hK :=
  le_antisymm (mainChannelCapacity_le_mainInfoCapacity hK hL hB)
    (mainInfoCapacity_le_mainChannelCapacity hK hL hB)

/-- **`\label{eq:RelessC}`**: feedback secrecy capacity is at most main-channel capacity. -/
theorem secrecyCapacity_le_mainChannelCapacity {K L : ℕ} {B : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hB : 0 ≤ B) :
    secrecyCapacity K L B ≤ mainChannelCapacity K L B :=
  (secrecyCapacity_le_mainInfoCapacity hK hL hB).trans
    (mainInfoCapacity_le_mainChannelCapacity hK hL hB)

/-! ### Greedy Dynamic-Programming Outer Bound -/

private def dpStep (K : ℕ) (B r : ℝ) : ℝ :=
  if r ≤ 0 then 1 else
    (r / (K : ℝ)) * Real.qaryEntropyBase 2 (min (r / 2) B / r) + ((K : ℝ) - r) / (K : ℝ)

/-- Greedy dynamic-programming value for `m` remaining steps starting from beam weight `r`. -/
def dpGreedyValue (K : ℕ) (B : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, r => dpStep K B r + dpGreedyValue K B m (r - min (r / 2) B)

/-- Unfolding of `dpGreedyValue` at `0` steps. -/
@[simp]
theorem dpGreedyValue_zero (K : ℕ) (B r : ℝ) : dpGreedyValue K B 0 r = 0 := by rw [dpGreedyValue]

/-- Step recurrence for `dpGreedyValue`. -/
theorem dpGreedyValue_succ (K : ℕ) (B : ℝ) (m : ℕ) (r : ℝ) :
    dpGreedyValue K B (m + 1) r =
      (if r ≤ 0 then 1 else
        (r / (K : ℝ)) * Real.qaryEntropyBase 2 (min (r / 2) B / r) +
          ((K : ℝ) - r) / (K : ℝ)) +
        dpGreedyValue K B m (r - min (r / 2) B) := by rw [dpGreedyValue, dpStep]

private lemma dpGreedyValue_Ico {K : ℕ} (hK : 0 < K) (B : ℝ) (m k : ℕ) :
    dpGreedyValue K B m (beamRem K B k) = ∑ j ∈ Finset.Ico k (k + m), outerBoundTerm K B j := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
      have hpos : 0 < beamRem K B k := beamRem_pos hK B k
      rw [dpGreedyValue_succ, ite_eq_right (not_le.mpr hpos), ← beamRem_succ, ← beamCount_def,
        ← outerBoundTerm_def, ih (k + 1), show k + (m + 1) = k + 1 + m by omega]
      exact (Finset.sum_eq_sum_Ico_succ_bot (by omega) _).symm

/-- Equality between `dpGreedyValue K B L K` and `∑ j ∈ Finset.range L, outerBoundTerm K B j`. -/
theorem dpGreedyValue_eq_sum_outerBoundTerm {K L : ℕ} {B : ℝ} (hK : 0 < K) :
    dpGreedyValue K B L (K : ℝ) = ∑ j ∈ Finset.range L, outerBoundTerm K B j := by
  rw [← beamRem_zero K B, dpGreedyValue_Ico hK B L 0, zero_add, Nat.Ico_zero_eq_range]

private lemma dpStep_le_one {K : ℕ} (hK : 0 < K) {B : ℝ} (hB : 0 ≤ B) {r : ℝ} (hr : 0 ≤ r) :
    dpStep K B r ≤ 1 := by
  rw [dpStep]; split_ifs with hle
  · exact le_rfl
  · have hr_pos : 0 < r := lt_of_not_ge hle
    have hK_pos : (0 : ℝ) < K := by positivity
    have hmul := mul_le_of_le_one_right (div_nonneg hr hK_pos.le) (Real.qaryEntropyBase_le_one
      (q := 2) (by decide) (div_nonneg (le_min (by positivity) hB) hr_pos.le)
      ((div_le_one hr_pos).mpr ((min_le_left (r / 2) B).trans (by linarith))))
    have h1 : r / (K : ℝ) + ((K : ℝ) - r) / (K : ℝ) = 1 := by field_simp; ring
    linarith

private lemma dpStep_eq_one_of_le {K : ℕ} (hK : 0 < K) {B r : ℝ} (hrB : r ≤ 2 * B) :
    dpStep K B r = 1 := by
  rw [dpStep]; split_ifs with hle
  · rfl
  · have hr_pos : 0 < r := lt_of_not_ge hle
    have hK_pos : (0 : ℝ) < K := by positivity
    rw [show min (r / 2) B / r = 1 / 2 by rw [min_eq_left (by linarith)]; field_simp,
      Real.qaryEntropyBase_two_half]
    field_simp; ring

private lemma radialEntropyCost_monotoneOn {B : ℝ} (hB : 0 < B) :
    MonotoneOn (fun r : ℝ ↦ r * (1 - Real.qaryEntropyBase 2 (B / r))) (Set.Ici (2 * B)) := by
  let g : ℝ → ℝ := fun r ↦ r * (1 - Real.qaryEntropyBase 2 (B / r))
  have hcont : ContinuousOn g (Set.Ici (2 * B)) := fun r hr ↦ by
    have hr0 : r ≠ 0 := by linarith [Set.mem_Ici.mp hr]
    exact (continuousAt_id.mul (continuousAt_const.sub ((Real.qaryEntropyBase_continuous 2
      ).continuousAt.comp (continuousAt_const.div continuousAt_id hr0)))).continuousWithinAt
  have hderiv : ∀ r ∈ interior (Set.Ici (2 * B)),
      HasDerivAt g (1 + Real.log (1 - B / r) / Real.log 2) r := fun r hr ↦ by
    rw [interior_Ici, Set.mem_Ioi] at hr
    have hr0 : r ≠ 0 := by linarith
    have hBr_lt : B / r < 1 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have hdiv : HasDerivAt (fun x : ℝ ↦ B / x) (-B / r ^ 2) r := by
      simpa [div_eq_mul_inv, neg_div, mul_neg] using (hasDerivAt_inv hr0).const_mul B
    have hq := ((Real.hasDerivAt_qaryEntropyBase 2 (div_pos hB (by linarith)).ne'
      (by linarith)).comp r hdiv).const_sub 1
    refine ((hasDerivAt_id r).mul hq).congr_deriv ?_
    dsimp only [Function.comp_def, id_eq]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.qaryEntropyBase_eq_logb]; simp only [Real.logb, Nat.cast_ofNat]
    norm_num; field_simp; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici (2 * B)) hcont
    (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
  change 0 ≤ deriv g r; rw [(hderiv r hr).deriv]; rw [interior_Ici, Set.mem_Ioi] at hr
  have hBr_lt : B / r < 1 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hlog_le : -Real.log 2 ≤ Real.log (1 - B / r) := by
    rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact Real.log_le_log (by norm_num) (by linarith)
  linarith [(le_div_iff₀ (Real.log_pos (by norm_num))).mpr
    (by linarith : -1 * Real.log 2 ≤ Real.log (1 - B / r))]

private lemma dpStep_antitone {K : ℕ} (hK : 0 < K) {B : ℝ} (hB : 0 ≤ B) :
    AntitoneOn (dpStep K B) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ h12; rw [Set.mem_Ici] at hr₁ hr₂
  rcases le_or_gt r₁ (2 * B) with hr1B | hr1B
  · rw [dpStep_eq_one_of_le hK hr1B]; exact dpStep_le_one hK hB hr₂
  · have hr2B : 2 * B < r₂ := hr1B.trans_le h12
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · rw [dpStep, dpStep, ite_eq_right (not_le.mpr (by linarith)),
        ite_eq_right (not_le.mpr (by linarith)), min_eq_right (by linarith),
        min_eq_right (by linarith)]
      simp only [zero_div, Real.qaryEntropyBase_zero, mul_zero, zero_add]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · have hform : ∀ r : ℝ, 2 * B < r →
          dpStep K B r = 1 - (r * (1 - Real.qaryEntropyBase 2 (B / r))) / (K : ℝ) := fun r hr ↦ by
        rw [dpStep, ite_eq_right (not_le.mpr (by linarith)), min_eq_right (by linarith)]
        field_simp; ring
      rw [hform r₁ hr1B, hform r₂ hr2B]
      exact sub_le_sub_left (div_le_div_of_nonneg_right (radialEntropyCost_monotoneOn hBpos
        (Set.mem_Ici.mpr hr1B.le) (Set.mem_Ici.mpr hr2B.le) h12) (by positivity)) 1

private lemma sub_min_half_mono {B r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) :
    r₁ - min (r₁ / 2) B ≤ r₂ - min (r₂ / 2) B := by
  rcases le_total (r₁ / 2) B with h1 | h1 <;> rcases le_total (r₂ / 2) B with h2 | h2 <;>
    simp [h1, h2] <;> linarith

/-- Monotonicity (antitonicity) of `dpGreedyValue K B m` in the remaining beam weight `r ≥ 0`. -/
theorem dpGreedyValue_antitone {K m : ℕ} {B r₁ r₂ : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) : dpGreedyValue K B m r₂ ≤ dpGreedyValue K B m r₁ := by
  induction m generalizing r₁ r₂ with
  | zero => simp
  | succ m ih =>
      have hstep := dpStep_antitone hK hB hr₁ (hr₁.trans hr₁₂) hr₁₂
      have htail := ih (by linarith [min_le_left (r₁ / 2) B]) (sub_min_half_mono hr₁₂)
      rw [dpGreedyValue_succ, dpGreedyValue_succ]
      change dpStep K B r₂ + dpGreedyValue K B m (r₂ - min (r₂ / 2) B) ≤
        dpStep K B r₁ + dpGreedyValue K B m (r₁ - min (r₁ / 2) B)
      linarith

private lemma dpGreedyValue_eq_natCast_of_le {K m : ℕ} {B r : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hrB : r ≤ 2 * B) : dpGreedyValue K B m r = (m : ℝ) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
      rw [dpGreedyValue_succ]
      change dpStep K B r + dpGreedyValue K B m (r - min (r / 2) B) = (m + 1 : ℕ)
      rw [dpStep_eq_one_of_le hK hrB, ih (by rw [min_eq_left (by linarith)]; linarith),
        Nat.cast_add, Nat.cast_one, add_comm]

/-- Trajectory comparison and induction step for `dpGreedyValue`. -/
theorem dp_outerBound_step_and_induction {K m : ℕ} {B : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    {r : ℕ → ℝ}
    (hr : ∀ j < m, 0 ≤ r (j + 1) ∧ 0 ≤ r j - r (j + 1) ∧ r j - r (j + 1) ≤ B) :
    ∑ j ∈ Finset.range m,
      (if r j ≤ 0 then ((K : ℝ) - r j) / (K : ℝ)
        else (r j / (K : ℝ)) * Real.qaryEntropyBase 2 ((r j - r (j + 1)) / r j) +
          ((K : ℝ) - r j) / (K : ℝ)) ≤
      dpGreedyValue K B m (r 0) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
      have hr01 := hr 0 (Nat.succ_pos m); have hK_pos : (0 : ℝ) < K := by positivity
      rcases le_or_gt (r 0) (2 * B) with hr0B | hr0B
      · rw [dpGreedyValue_eq_natCast_of_le hK hB hr0B]
        refine (Finset.sum_le_sum fun j hj ↦ (?_ : _ ≤ (1 : ℝ))).trans (by simp)
        have hb := hr j (Finset.mem_range.mp hj)
        have hrj_nn : 0 ≤ r j := by linarith [hb.1, hb.2.1]
        split_ifs with hle
        · rw [le_antisymm hle hrj_nn, sub_zero, div_self hK_pos.ne']
        · have hrj_pos : 0 < r j := lt_of_not_ge hle
          have hmul := mul_le_of_le_one_right (div_nonneg hrj_pos.le hK_pos.le)
            (Real.qaryEntropyBase_le_one (q := 2) (by decide)
              (div_nonneg hb.2.1 hrj_pos.le) ((div_le_one hrj_pos).mpr (by linarith [hb.1])))
          have h1 : r j / (K : ℝ) + ((K : ℝ) - r j) / (K : ℝ) = 1 := by field_simp; ring
          linarith
      · have hr0_pos : 0 < r 0 := by linarith
        have hm : min (r 0 / 2) B = B := min_eq_right (by linarith)
        have hratio_le : (r 0 - r 1) / r 0 ≤ B / r 0 :=
          div_le_div_of_nonneg_right hr01.2.2 hr0_pos.le
        have hB_half : B / r 0 ≤ 1 - 1 / (2 : ℝ) := by
          rw [show (1 : ℝ) - 1 / (2 : ℝ) = 1 / 2 by norm_num, div_le_iff₀ hr0_pos]; linarith
        have hmono := (Real.qaryEntropyBase_strictMonoOn (by decide)).monotoneOn
          ⟨div_nonneg hr01.2.1 hr0_pos.le, hratio_le.trans hB_half⟩
          ⟨div_nonneg hB hr0_pos.le, hB_half⟩ hratio_le
        have hhead : (if r 0 ≤ 0 then ((K : ℝ) - r 0) / (K : ℝ)
            else (r 0 / (K : ℝ)) * Real.qaryEntropyBase 2 ((r 0 - r 1) / r 0) +
              ((K : ℝ) - r 0) / (K : ℝ)) ≤ dpStep K B (r 0) := by
          rw [ite_eq_right (not_le.mpr hr0_pos), dpStep, ite_eq_right (not_le.mpr hr0_pos), hm]
          linarith [mul_le_mul_of_nonneg_left hmono (div_nonneg hr0_pos.le hK_pos.le)]
        have hih := ih (r := fun j ↦ r (j + 1)) fun j hj ↦ hr (j + 1) (Nat.succ_lt_succ hj)
        have hanti := dpGreedyValue_antitone (m := m) (r₁ := r 0 - min (r 0 / 2) B) (r₂ := r 1)
          hK hB (by rw [hm]; linarith) (by rw [hm]; linarith [hr01.2.2])
        rw [Finset.sum_range_succ', dpGreedyValue_succ]
        change (∑ j ∈ Finset.range m, _) + _ ≤
          dpStep K B (r 0) + dpGreedyValue K B m (r 0 - min (r 0 / 2) B)
        linarith

/-! ### Zero-Feedback Prefix Weights and Perspective Jensen Bound -/

private lemma sum_fin_succ {α M : Type*} [Fintype α] [AddCommMonoid M]
    (n : ℕ) (f : (Fin (n + 1) → α) → M) :
    ∑ x : Fin (n + 1) → α, f x = ∑ xPrev : Fin n → α, ∑ a : α, f (Fin.snoc xPrev a) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]; rfl

private def zeroFbProb {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) :
    ∀ (k : ℕ), k ≤ L → (Fin k → AllowedInput K B) → ℝ≥0∞
  | 0, _, _ => 1
  | k + 1, hk, x => zeroFbProb P k (Nat.le_of_lt hk) (Fin.init x) *
      P ⟨k, hk⟩ (fun u ↦ (Fin.init x u, false)) (x (Fin.last k))

private def legitPrefixProd {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) (sL : Fin K) :
    ∀ (k : ℕ), k ≤ L → (Fin k → AllowedInput K B) → ℝ≥0∞
  | 0, _, _ => 1
  | k + 1, hk, x => legitPrefixProd P sL k (Nat.le_of_lt hk) (Fin.init x) *
      P ⟨k, hk⟩ (fun u ↦ (Fin.init x u, bbpOutput sL (Fin.init x u).1)) (x (Fin.last k))

private lemma pmf_sum_coe {α : Type*} [Fintype α] (p : PMF α) : ∑ x : α, p x = 1 := by
  rw [← tsum_fintype (L := .unconditional α)]; exact p.tsum_coe

private lemma sum_zeroFbProb {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) :
    ∀ (k : ℕ) (hk : k ≤ L), ∑ x : Fin k → AllowedInput K B, zeroFbProb P k hk x = 1
  | 0, _ => by simp [zeroFbProb]
  | k + 1, hk => by
      classical
      rw [sum_fin_succ]
      have hrow : ∀ xPrev : Fin k → AllowedInput K B,
          (∑ a : AllowedInput K B, zeroFbProb P (k + 1) hk (Fin.snoc xPrev a)) =
            zeroFbProb P k (Nat.le_of_lt hk) xPrev := fun xPrev ↦ by
        simp_rw [zeroFbProb, Fin.init_snoc, Fin.snoc_last, ← Finset.mul_sum, pmf_sum_coe, mul_one]
      simp_rw [hrow, sum_zeroFbProb P k (Nat.le_of_lt hk)]

private lemma zeroFbProb_le_one {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : Fin k → AllowedInput K B), zeroFbProb P k hk x ≤ 1
  | 0, _, _ => le_rfl
  | k + 1, hk, x =>
      mul_le_one' (zeroFbProb_le_one P k (Nat.le_of_lt hk) (Fin.init x)) (PMF.coe_le_one _ _)

private lemma legitPrefixProd_le_one {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) (sL : Fin K) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : Fin k → AllowedInput K B), legitPrefixProd P sL k hk x ≤ 1
  | 0, _, _ => le_rfl
  | k + 1, hk, x =>
      mul_le_one' (legitPrefixProd_le_one P sL k (Nat.le_of_lt hk) (Fin.init x))
        (PMF.coe_le_one _ _)

private lemma legitPrefixProd_eq_prod {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B)
    (sL : Fin K) (x : Fin L → AllowedInput K B) :
    ∀ (m : ℕ) (hm : m ≤ L),
      legitPrefixProd P sL m hm (fun u : Fin m ↦ x ⟨u.val, u.isLt.trans_le hm⟩) =
        ∏ u : Fin m, P ⟨u.val, u.isLt.trans_le hm⟩
          (fun r : Fin u.val ↦ (x ⟨r.val, r.isLt.trans (u.isLt.trans_le hm)⟩,
            bbpOutput sL (x ⟨r.val, r.isLt.trans (u.isLt.trans_le hm)⟩).1))
          (x ⟨u.val, u.isLt.trans_le hm⟩)
  | 0, _ => by simp [legitPrefixProd]
  | m + 1, hm => by
      rw [legitPrefixProd, Fin.prod_univ_castSucc]
      have hinit : Fin.init (fun u : Fin (m + 1) ↦ x ⟨u.val, u.isLt.trans_le hm⟩) =
          fun u : Fin m ↦ x ⟨u.val, u.isLt.trans_le (Nat.le_of_lt hm)⟩ := rfl
      rw [hinit, legitPrefixProd_eq_prod P sL x m (Nat.le_of_lt hm)]; rfl

private lemma blockJointPMF_embedLegit_apply {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalLegitInput K L B) (sL sE : Fin K) (x : Fin L → AllowedInput K B) :
    blockJointPMF hK (embedLegit P) (sL, sE, x) =
      (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)⁻¹ * legitPrefixProd P sL L le_rfl x := by
  rw [blockJointPMF_apply, legitPrefixProd_eq_prod P sL x L le_rfl]; rfl

private lemma sum_legitPrefixProd_prefix {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B)
    (sL : Fin K) (m : ℕ) :
    ∀ (k : ℕ) (hm : m ≤ k) (hk : k ≤ L) (xPref : Fin m → AllowedInput K B),
      ∑ x : Fin k → AllowedInput K B,
        (if (fun u : Fin m ↦ x ⟨u.val, u.isLt.trans_le hm⟩) = xPref then
          legitPrefixProd P sL k hk x else 0) = legitPrefixProd P sL m (hm.trans hk) xPref := by
  classical
  intro k; induction k with
  | zero =>
      intro hm hk xPref; obtain rfl : m = 0 := Nat.le_zero.mp hm
      exact (Finset.sum_eq_single xPref (fun x _ hx ↦ ite_eq_right fun _ ↦ hx
        (Subsingleton.elim x xPref)) (fun hx ↦ False.elim (hx (Finset.mem_univ _)))).trans (by simp)
  | succ k ih =>
      intro hm hk xPref; rcases hm.eq_or_lt with rfl | hlt
      · exact (Finset.sum_eq_single xPref (fun x _ hx ↦ ite_eq_right fun h ↦ hx h)
          (fun hx ↦ False.elim (hx (Finset.mem_univ _)))).trans (by simp)
      · have hm' : m ≤ k := Nat.lt_succ_iff.mp hlt; rw [sum_fin_succ]
        refine (Finset.sum_congr rfl fun xPrev _ ↦ ?_).trans (ih hm' (Nat.le_of_lt hk) xPref)
        have hpref : ∀ a : AllowedInput K B, (fun u : Fin m ↦ Fin.snoc
            (α := fun _ ↦ AllowedInput K B) xPrev a ⟨u.val, u.isLt.trans_le hm⟩) =
            fun u : Fin m ↦ xPrev ⟨u.val, u.isLt.trans_le hm'⟩ := fun a ↦ funext fun u ↦
          Fin.snoc_castSucc (α := fun _ ↦ AllowedInput K B) a xPrev ⟨u.val, u.isLt.trans_le hm'⟩
        simp_rw [hpref]
        by_cases h : (fun u : Fin m ↦ xPrev ⟨u.val, u.isLt.trans_le hm'⟩) = xPref
        · simp_rw [ite_eq_left h, legitPrefixProd, Fin.init_snoc, Fin.snoc_last,
            ← Finset.mul_sum, pmf_sum_coe, mul_one]
        · simp_rw [ite_eq_right h, Finset.sum_const_zero]

private lemma legitPrefixProd_eq_zeroFbProb {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B)
    (sL : Fin K) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : Fin k → AllowedInput K B),
      (∀ u : Fin k, u.val + 1 < k → bbpOutput sL (x u).1 = false) →
        legitPrefixProd P sL k hk x = zeroFbProb P k hk x
  | 0, _, _, _ => rfl
  | k + 1, hk, x, hx => by
      have hxInit : ∀ u : Fin k, bbpOutput sL (Fin.init x u).1 = false :=
        fun u ↦ hx u.castSucc (Nat.succ_lt_succ u.isLt)
      rw [legitPrefixProd, zeroFbProb,
        legitPrefixProd_eq_zeroFbProb P sL k (Nat.le_of_lt hk) (Fin.init x) fun u _ ↦ hxInit u,
        show (fun u ↦ (Fin.init x u, bbpOutput sL (Fin.init x u).1)) =
          fun u ↦ (Fin.init x u, false) from funext fun u ↦ by rw [hxInit u]]

private def zeroFbWeight {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) (k : ℕ) (s : Fin K) : ℝ :=
  if hk : k ≤ L then ∑ x : Fin k → AllowedInput K B,
    if ∀ u : Fin k, bbpOutput s (x u).1 = false then (zeroFbProb P k hk x).toReal else 0 else 0

private def zeroFbHitWeight {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B)
    (k : ℕ) (s : Fin K) : ℝ :=
  if hk : k + 1 ≤ L then ∑ x : Fin (k + 1) → AllowedInput K B,
    if (∀ u : Fin k, bbpOutput s (Fin.init x u).1 = false) ∧
        bbpOutput s (x (Fin.last k)).1 = true then
      (zeroFbProb P (k + 1) hk x).toReal else 0 else 0

private def zeroFbRem {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) (k : ℕ) : ℝ :=
  ∑ s : Fin K, zeroFbWeight P k s

private lemma zeroFbWeight_nonneg {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B)
    (k : ℕ) (s : Fin K) : 0 ≤ zeroFbWeight P k s := by
  rw [zeroFbWeight]; split_ifs
  exacts [Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg], le_rfl]

private lemma zeroFbHitWeight_nonneg {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B)
    (k : ℕ) (s : Fin K) : 0 ≤ zeroFbHitWeight P k s := by
  rw [zeroFbHitWeight]; split_ifs
  exacts [Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg], le_rfl]

private lemma zeroFbRem_nonneg {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) (k : ℕ) :
    0 ≤ zeroFbRem P k := Finset.sum_nonneg fun s _ ↦ zeroFbWeight_nonneg P k s

private lemma zeroFbRem_zero {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) :
    zeroFbRem P 0 = (K : ℝ) := by simp [zeroFbRem, zeroFbWeight, zeroFbProb]

private lemma zeroFbWeight_eq_add_hit {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B)
    (k : ℕ) (hk : k + 1 ≤ L) (s : Fin K) :
    zeroFbWeight P k s = zeroFbWeight P (k + 1) s + zeroFbHitWeight P k s := by
  classical
  have hk0 : k ≤ L := Nat.le_of_lt hk
  rw [zeroFbWeight, dite_eq_left hk0, zeroFbWeight, dite_eq_left hk, zeroFbHitWeight,
    dite_eq_left hk]
  have hsum1 :
      (∑ x : Fin k → AllowedInput K B,
        if ∀ u : Fin k, bbpOutput s (x u).1 = false then (zeroFbProb P k hk0 x).toReal else 0) =
      ∑ x : Fin (k + 1) → AllowedInput K B,
        if ∀ u : Fin k, bbpOutput s (Fin.init x u).1 = false then
          (zeroFbProb P (k + 1) hk x).toReal else 0 := by
    symm; rw [sum_fin_succ]; refine Finset.sum_congr rfl fun xPrev _ ↦ ?_
    simp_rw [Fin.init_snoc]
    by_cases hx : ∀ u : Fin k, bbpOutput s (xPrev u).1 = false
    · simp_rw [ite_eq_left hx, zeroFbProb, Fin.init_snoc, Fin.snoc_last, ENNReal.toReal_mul,
        ← Finset.mul_sum, ← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top _ a, pmf_sum_coe,
        ENNReal.toReal_one, mul_one]
    · simp_rw [ite_eq_right hx, Finset.sum_const_zero]
  rw [hsum1, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h1 : ∀ u : Fin k, bbpOutput s (Fin.init x u).1 = false
  · cases h2 : bbpOutput s (x (Fin.last k)).1
    · have h12 : ∀ u : Fin (k + 1), bbpOutput s (x u).1 = false := Fin.lastCases h2 (fun v ↦ h1 v)
      simp [h1, h12]
    · have : ¬ ∀ u : Fin (k + 1), bbpOutput s (x u).1 = false :=
        fun h ↦ Bool.noConfusion (h2.symm.trans (h (Fin.last k)))
      simp [h1, this]
  · have : ¬ ∀ u : Fin (k + 1), bbpOutput s (x u).1 = false := fun h ↦ h1 fun u ↦ h u.castSucc
    simp [h1, this]

private lemma sum_zeroFbHitWeight_le {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B)
    (k : ℕ) (hk : k + 1 ≤ L) : ∑ s : Fin K, zeroFbHitWeight P k s ≤ B := by
  classical
  have hk0 : k ≤ L := Nat.le_of_lt hk
  simp_rw [zeroFbHitWeight, dite_eq_left hk]
  have hterm : ∀ s : Fin K, (∑ x : Fin (k + 1) → AllowedInput K B,
        if (∀ u : Fin k, bbpOutput s (Fin.init x u).1 = false) ∧
            bbpOutput s (x (Fin.last k)).1 = true then (zeroFbProb P (k + 1) hk x).toReal else 0) =
      ∑ xPrev : Fin k → AllowedInput K B, ∑ a : AllowedInput K B,
        (zeroFbProb P k hk0 xPrev).toReal * (P ⟨k, hk⟩ (fun u ↦ (xPrev u, false)) a).toReal *
          (if (∀ u : Fin k, bbpOutput s (xPrev u).1 = false) ∧ bbpOutput s a.1 = true then 1
            else 0) := fun s ↦ by
    rw [sum_fin_succ]; refine Finset.sum_congr rfl fun xPrev _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    simp [zeroFbProb, ENNReal.toReal_mul]
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hswap : ∀ xPrev : Fin k → AllowedInput K B, (∑ s : Fin K, ∑ a : AllowedInput K B,
        (zeroFbProb P k hk0 xPrev).toReal * (P ⟨k, hk⟩ (fun u ↦ (xPrev u, false)) a).toReal *
          (if (∀ u : Fin k, bbpOutput s (xPrev u).1 = false) ∧ bbpOutput s a.1 = true then 1
            else 0)) ≤ (zeroFbProb P k hk0 xPrev).toReal * B := fun xPrev ↦ by
    rw [Finset.sum_comm]; simp_rw [mul_assoc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun (a : AllowedInput K B) _ ↦
      mul_le_mul_of_nonneg_left (c := B) ?_ ENNReal.toReal_nonneg).trans_eq ?_)
      ENNReal.toReal_nonneg
    · have hc : (∑ s : Fin K, if (∀ u : Fin k, bbpOutput s (xPrev u).1 = false) ∧
          bbpOutput s a.1 = true then (1 : ℝ) else 0) ≤
          ∑ s : Fin K, if a.1 s then (1 : ℝ) else 0 := Finset.sum_le_sum fun s _ ↦ by
        rw [bbpOutput_def]; split_ifs <;> simp_all
      exact hc.trans ((bbpCost_eq_sum a.1).symm.trans_le a.2)
    · rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top _ a,
        pmf_sum_coe, ENNReal.toReal_one, one_mul]
  refine (Finset.sum_le_sum fun xPrev _ ↦ hswap xPrev).trans_eq ?_
  rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun x _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
    (zeroFbProb_le_one P k hk0 x), sum_zeroFbProb P k hk0, ENNReal.toReal_one, one_mul]

private lemma measureReal_prefix_event {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalLegitInput K L B) (m : ℕ) (hm : m ≤ L)
    (A : (Fin m → AllowedInput K B) → Prop) [DecidablePred A] (s : Fin K) :
    (blockJointPMF hK (embedLegit P)).toMeasure.real
        {st | st.1 = s ∧ A (fun u : Fin m ↦ st.2.2 ⟨u.val, u.isLt.trans_le hm⟩)} =
      (K : ℝ)⁻¹ * ∑ xPref : Fin m → AllowedInput K B,
        if A xPref then (legitPrefixProd P s m hm xPref).toReal else 0 := by
  classical
  let q := blockJointPMF hK (embedLegit P)
  let S : Set (Fin K × Fin K × (Fin L → AllowedInput K B)) :=
    {st | st.1 = s ∧ A (fun u : Fin m ↦ st.2.2 ⟨u.val, u.isLt.trans_le hm⟩)}
  have hmeas : q.toMeasure S = (K : ℝ≥0∞)⁻¹ * ∑ xPref : Fin m → AllowedInput K B,
      if A xPref then legitPrefixProd P s m hm xPref else 0 := by
    rw [PMF.toMeasure_apply_fintype, Fintype.sum_prod_type, Finset.sum_eq_single s
      (fun sL _ hsL ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [S, hsL])
      (fun hs ↦ False.elim (hs (Finset.mem_univ _))), Fintype.sum_prod_type]
    have hsE : ∀ sE : Fin K, (∑ x : Fin L → AllowedInput K B, S.indicator q (s, sE, x)) =
        (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)⁻¹ * ∑ xPref : Fin m → AllowedInput K B,
          if A xPref then legitPrefixProd P s m hm xPref else 0 := fun sE ↦ by
      let proj : (Fin L → AllowedInput K B) → (Fin m → AllowedInput K B) :=
        fun x u ↦ x ⟨u.val, u.isLt.trans_le hm⟩
      have hind : ∀ x, S.indicator q (s, sE, x) = (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)⁻¹ *
          (if A (proj x) then legitPrefixProd P s L le_rfl x else 0) := fun x ↦ by
        rw [Set.indicator_apply]
        by_cases hx : A (proj x) <;> simp [S, proj, hx, q, blockJointPMF_embedLegit_apply]
      simp_rw [hind, ← Finset.mul_sum]; congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun xPref _ ↦ ?_; rw [Finset.sum_filter]
      by_cases hA : A xPref
      · rw [ite_eq_left hA, ← sum_legitPrefixProd_prefix P s m L hm le_rfl xPref]
        exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : proj x = xPref <;> simp [hx, hA, proj]
      · rw [ite_eq_right hA]
        exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : proj x = xPref <;> simp [hx, hA]
    simp_rw [hsE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc (K : ℝ≥0∞),
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hK.ne') (ENNReal.natCast_ne_top K), one_mul]
  rw [Measure.real, hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> simp [ne_top_of_le_ne_top ENNReal.one_ne_top
      (legitPrefixProd_le_one P s m hm x)]]
  exact congrArg ((K : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp)

private lemma measureReal_zeroFb {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalLegitInput K L B) (j : Fin L) (s : Fin K) :
    (blockJointPMF hK (embedLegit P)).toMeasure.real
        {st | st.1 = s ∧ (fun u : Fin j.val ↦
          bbpOutput st.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1) = fun _ ↦ false} =
      (K : ℝ)⁻¹ * zeroFbWeight P j.val s := by
  classical
  have hj : j.val ≤ L := j.isLt.le
  have hset : {st : Fin K × Fin K × (Fin L → AllowedInput K B) | st.1 = s ∧
      (fun u : Fin j.val ↦ bbpOutput st.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1) =
        fun _ ↦ false} = {st | st.1 = s ∧
      ∀ u : Fin j.val, bbpOutput s (st.2.2 ⟨u.val, u.isLt.trans_le hj⟩).1 = false} := by
    ext st; simp only [Set.mem_ofPred_eq, funext_iff]
    exact and_congr_right fun hs ↦ by subst hs; rfl
  rw [hset, measureReal_prefix_event hK P j.val hj
    (fun xPref ↦ ∀ u : Fin j.val, bbpOutput s (xPref u).1 = false) s, zeroFbWeight,
    dite_eq_left hj]
  exact congrArg ((K : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun xPref _ ↦ by
    split_ifs with hx <;> [rw [legitPrefixProd_eq_zeroFbProb P s j.val hj xPref fun u _ ↦ hx u];
      rfl])

private lemma measureReal_zeroFbHit {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalLegitInput K L B) (j : Fin L) (s : Fin K) :
    (blockJointPMF hK (embedLegit P)).toMeasure.real
        {st | bbpOutput st.1 (st.2.2 j).1 = true ∧ st.1 = s ∧ (fun u : Fin j.val ↦
          bbpOutput st.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1) = fun _ ↦ false} =
      (K : ℝ)⁻¹ * zeroFbHitWeight P j.val s := by
  classical
  have hj1 : j.val + 1 ≤ L := j.isLt
  let A : (Fin (j.val + 1) → AllowedInput K B) → Prop := fun xPref ↦
    (∀ u : Fin j.val, bbpOutput s (Fin.init xPref u).1 = false) ∧
      bbpOutput s (xPref (Fin.last j.val)).1 = true
  have hset : {st : Fin K × Fin K × (Fin L → AllowedInput K B) |
      bbpOutput st.1 (st.2.2 j).1 = true ∧ st.1 = s ∧ (fun u : Fin j.val ↦
        bbpOutput st.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1) = fun _ ↦ false} =
      {st | st.1 = s ∧ A (fun u : Fin (j.val + 1) ↦ st.2.2 ⟨u.val, u.isLt.trans_le hj1⟩)} := by
    ext st; simp only [Set.mem_ofPred_eq, funext_iff, A]
    exact ⟨fun ⟨h1, hs, h0⟩ ↦ ⟨hs, fun u ↦ hs ▸ h0 u, hs ▸ h1⟩,
      fun ⟨hs, h0, h1⟩ ↦ ⟨hs ▸ h1, hs, fun u ↦ hs ▸ h0 u⟩⟩
  rw [hset, measureReal_prefix_event hK P (j.val + 1) hj1 A s, zeroFbHitWeight, dite_eq_left hj1]
  exact congrArg ((K : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun xPref _ ↦ by
    split_ifs with hx <;> [rw [legitPrefixProd_eq_zeroFbProb P s (j.val + 1) hj1 xPref
      fun u hu ↦ hx.1 ⟨u.val, Nat.lt_of_succ_lt_succ hu⟩]; rfl])

private lemma bin_cond_sum_eq {q p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hq : q = p₁ + p₀) :
    (p₁ * Real.log (q / p₁) + p₀ * Real.log (q / p₀)) / Real.log 2 =
      q * Real.qaryEntropyBase 2 (p₁ / q) := by
  by_cases hq0 : q = 0
  · simp [hq0, show p₁ = 0 by linarith, show p₀ = 0 by linarith]
  · by_cases hp₁0 : p₁ = 0
    · simp [hp₁0, show p₀ = q by linarith, div_self hq0]
    · by_cases hp₀0 : p₀ = 0
      · simp [hp₀0, show p₁ = q by linarith, div_self hq0]
      · have h1m : 1 - p₁ / q = p₀ / q := by rw [hq]; field_simp; ring
        rw [Real.qaryEntropyBase_eq_logb, h1m]; simp only [Real.logb, Nat.cast_ofNat]; norm_num
        rw [Real.log_div hp₁0 hq0, Real.log_div hq0 hp₁0, Real.log_div hp₀0 hq0,
          Real.log_div hq0 hp₀0]
        field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; ring

private lemma bitCondEntropyRV_bool_eq_sum {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (U : Ω → Bool) (V : Ω → Y)
    (hU : Measurable U) (hV : Measurable V) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    bitCondEntropyRV U V μ = ∑ y : Y, μ.real {ω | V ω = y} *
      Real.qaryEntropyBase 2 (μ.real {ω | U ω = true ∧ V ω = y} / μ.real {ω | V ω = y}) := by
  let ρ := μ.map fun ω ↦ (U ω, V ω)
  have hfst_snd : ∀ y : Y, ρ.snd.real {y} = μ.real {ω | V ω = y} := fun y ↦ by
    rw [Measure.snd_map_prodMk₀ hU.aemeasurable hV.aemeasurable, Measure.real, Measure.real,
      Measure.map_apply hV (measurableSet_singleton y)]; rfl
  have hcell : ∀ (b : Bool) (y : Y), ρ.real {(b, y)} = μ.real {ω | U ω = b ∧ V ω = y} :=
    fun b y ↦ by
      rw [Measure.real, Measure.real, Measure.map_apply (hU.prodMk hV) (measurableSet_singleton _)]
      congr 2; ext ω; simp [Prod.ext_iff]
  have hsplit : ∀ y : Y, ρ.snd.real {y} = ρ.real {(true, y)} + ρ.real {(false, y)} := fun y ↦ by
    rw [hfst_snd, hcell, hcell]
    have hdisj : Disjoint {ω | U ω = true ∧ V ω = y} {ω | U ω = false ∧ V ω = y} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ Bool.noConfusion (h1.1.symm.trans h2.1)
    have hunion : {ω | U ω = true ∧ V ω = y} ∪ {ω | U ω = false ∧ V ω = y} = {ω | V ω = y} := by
      ext ω; cases h : U ω <;> simp [h]
    rw [← hunion, measureReal_union hdisj
      ((hU (measurableSet_singleton false)).inter (hV (measurableSet_singleton y)))]
  rw [bitCondEntropyRV_def, condEntropyRVReal_def, condEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool, bin_cond_sum_eq measureReal_nonneg measureReal_nonneg (hsplit y),
    hfst_snd, hcell]

private lemma bitCondEntropyRV_step_le {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalLegitInput K L B) (j : Fin L) :
    let μ := (blockJointPMF hK (embedLegit P)).toMeasure
    bitCondEntropyRV (fun st ↦ bbpOutput st.1 (st.2.2 j).1)
      (fun st ↦ (st.1, fun u : Fin j.val ↦
        bbpOutput st.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1)) μ ≤
      if zeroFbRem P j.val ≤ 0 then ((K : ℝ) - zeroFbRem P j.val) / (K : ℝ)
      else (zeroFbRem P j.val / (K : ℝ)) * Real.qaryEntropyBase 2
          ((zeroFbRem P j.val - zeroFbRem P (j.val + 1)) / zeroFbRem P j.val) +
        ((K : ℝ) - zeroFbRem P j.val) / (K : ℝ) := by
  classical
  let μ := (blockJointPMF hK (embedLegit P)).toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  let U : Fin K × Fin K × (Fin L → AllowedInput K B) → Bool := fun st ↦ bbpOutput st.1 (st.2.2 j).1
  let V : Fin K × Fin K × (Fin L → AllowedInput K B) → Fin K × (Fin j.val → Bool) :=
    fun st ↦ (st.1, fun u ↦ bbpOutput st.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1)
  let q : Fin K → (Fin j.val → Bool) → ℝ := fun s y ↦ μ.real {st | V st = (s, y)}
  let p : Fin K → (Fin j.val → Bool) → ℝ := fun s y ↦ μ.real {st | U st = true ∧ V st = (s, y)}
  let y0 : Fin j.val → Bool := fun _ ↦ false
  have hV : ∀ s, q s y0 = (K : ℝ)⁻¹ * zeroFbWeight P j.val s :=
    fun s ↦ by simpa [q, V, y0, Prod.ext_iff] using measureReal_zeroFb hK P j s
  have hUV : ∀ s, p s y0 = (K : ℝ)⁻¹ * zeroFbHitWeight P j.val s :=
    fun s ↦ by simpa [p, U, V, y0, Prod.ext_iff, and_assoc] using measureReal_zeroFbHit hK P j s
  change bitCondEntropyRV U V μ ≤ _
  rw [bitCondEntropyRV_bool_eq_sum U V Measurable.of_discrete Measurable.of_discrete μ,
    Fintype.sum_prod_type]
  simp_rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y0), Finset.sum_add_distrib]
  have hzero_mass : ∑ s, q s y0 = zeroFbRem P j.val / (K : ℝ) := by
    simp_rw [hV, ← Finset.mul_sum]; rw [← zeroFbRem, div_eq_inv_mul]
  have hne_bound :
      (∑ s, ∑ y ∈ Finset.univ.erase y0, q s y * Real.qaryEntropyBase 2 (p s y / q s y)) ≤
        ((K : ℝ) - zeroFbRem P j.val) / (K : ℝ) := by
    have hle : (∑ s, ∑ y ∈ Finset.univ.erase y0, q s y * Real.qaryEntropyBase 2 (p s y / q s y)) ≤
        ∑ s, ∑ y ∈ Finset.univ.erase y0, q s y :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun y _ ↦ by
        by_cases hq0 : q s y = 0
        · simp [hq0]
        · have hq_pos : 0 < q s y := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq0)
          exact mul_le_of_le_one_right hq_pos.le (Real.qaryEntropyBase_le_one (q := 2) (by decide)
            (div_nonneg measureReal_nonneg hq_pos.le)
            ((div_le_one hq_pos).mpr (measureReal_mono fun _ h ↦ h.2)))
    have hsum_V : (∑ s, q s y0) + ∑ s, ∑ y ∈ Finset.univ.erase y0, q s y = 1 := by
      have : IsProbabilityMeasure (μ.map V) := ⟨by rw [Measure.map_apply Measurable.of_discrete
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have h1 : ∑ sy, (μ.map V).real {sy} = 1 := by
        rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
      rw [Fintype.sum_prod_type] at h1
      simp_rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y0),
        Finset.sum_add_distrib, Measure.real,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)] at h1
      exact h1
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have htot : (∑ s, ∑ y ∈ Finset.univ.erase y0, q s y) = 1 - zeroFbRem P j.val / (K : ℝ) := by
      linarith [hsum_V, hzero_mass]
    exact hle.trans_eq (by rw [htot]; field_simp)
  have h0_eq : (∑ s, q s y0 * Real.qaryEntropyBase 2 (p s y0 / q s y0)) =
      (K : ℝ)⁻¹ * ∑ s, zeroFbWeight P j.val s *
        Real.qaryEntropyBase 2 (zeroFbHitWeight P j.val s / zeroFbWeight P j.val s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hV, hUV, mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hK.ne')), mul_assoc]
  change (∑ s, q s y0 * Real.qaryEntropyBase 2 (p s y0 / q s y0)) +
      (∑ s, ∑ y ∈ Finset.univ.erase y0, q s y * Real.qaryEntropyBase 2 (p s y / q s y)) ≤ _
  split_ifs with hr0
  · have hw0 : ∀ s : Fin K, zeroFbWeight P j.val s = 0 := fun s ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ ↦ zeroFbWeight_nonneg P j.val s')).mp
        (le_antisymm hr0 (zeroFbRem_nonneg P j.val)) s (Finset.mem_univ s)
    rw [h0_eq]; simp only [hw0, zero_mul, Finset.sum_const_zero, mul_zero, zero_add]
    exact hne_bound
  · have hr_pos : 0 < zeroFbRem P j.val := lt_of_not_ge hr0
    let wt : Fin K → ℝ := fun s ↦ zeroFbWeight P j.val s / zeroFbRem P j.val
    let pt : Fin K → ℝ := fun s ↦
      if zeroFbWeight P j.val s = 0 then 0 else zeroFbHitWeight P j.val s / zeroFbWeight P j.val s
    have hwt_nn : ∀ s ∈ Finset.univ, 0 ≤ wt s :=
      fun s _ ↦ div_nonneg (zeroFbWeight_nonneg P j.val s) hr_pos.le
    have hwt_sum : ∑ s : Fin K, wt s = 1 := by
      rw [← Finset.sum_div, ← zeroFbRem, div_self hr_pos.ne']
    have hpt_mem : ∀ s ∈ Finset.univ, pt s ∈ Set.Icc (0 : ℝ) 1 := fun s _ ↦ by
      dsimp only [pt]; split_ifs with hws
      · exact ⟨le_rfl, zero_le_one⟩
      · have hw_pos : 0 < zeroFbWeight P j.val s :=
          lt_of_le_of_ne (zeroFbWeight_nonneg P j.val s) (Ne.symm hws)
        have hdiff := zeroFbWeight_eq_add_hit P j.val j.isLt s
        exact ⟨div_nonneg (zeroFbHitWeight_nonneg P j.val s) hw_pos.le,
          (div_le_one hw_pos).mpr (by linarith [zeroFbWeight_nonneg P (j.val + 1) s])⟩
    have hjensen := (Real.strictConcaveOn_qaryEntropyBase (q := 2) (by decide)).concaveOn.le_map_sum
      hwt_nn hwt_sum hpt_mem
    have hsum_eq : (∑ s : Fin K, zeroFbWeight P j.val s *
        Real.qaryEntropyBase 2 (zeroFbHitWeight P j.val s / zeroFbWeight P j.val s)) =
        zeroFbRem P j.val * ∑ s : Fin K, wt s • Real.qaryEntropyBase 2 (pt s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [wt, pt, smul_eq_mul]; by_cases hws : zeroFbWeight P j.val s = 0
      · simp [hws]
      · rw [ite_eq_right hws]; field_simp [hr_pos.ne']
    have havg_eq : ∑ s : Fin K, wt s • pt s =
        (zeroFbRem P j.val - zeroFbRem P (j.val + 1)) / zeroFbRem P j.val := by
      have hterm : ∀ s : Fin K, wt s • pt s = zeroFbHitWeight P j.val s / zeroFbRem P j.val :=
        fun s ↦ by
          have hdiff := zeroFbWeight_eq_add_hit P j.val j.isLt s
          dsimp only [wt, pt, smul_eq_mul]; by_cases hws : zeroFbWeight P j.val s = 0
          · have h0 : zeroFbHitWeight P j.val s = 0 := by
              linarith [zeroFbHitWeight_nonneg P j.val s,
                zeroFbWeight_nonneg P (j.val + 1) s]
            simp [hws, h0]
          · rw [ite_eq_right hws]; field_simp [hws]
      simp_rw [hterm, ← Finset.sum_div]; congr 1; simp_rw [zeroFbRem, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      linarith [zeroFbWeight_eq_add_hit P j.val j.isLt s]
    rw [havg_eq] at hjensen
    have hjensen' : (K : ℝ)⁻¹ * ∑ s : Fin K, zeroFbWeight P j.val s *
        Real.qaryEntropyBase 2 (zeroFbHitWeight P j.val s / zeroFbWeight P j.val s) ≤
        (zeroFbRem P j.val / (K : ℝ)) * Real.qaryEntropyBase 2
          ((zeroFbRem P j.val - zeroFbRem P (j.val + 1)) / zeroFbRem P j.val) := by
      rw [hsum_eq, ← mul_assoc, ← div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hjensen (div_nonneg hr_pos.le (by positivity))
    linarith [h0_eq, hjensen', hne_bound]

/-! ### Theorem 1 (`thm:upper`) Outer Bound -/

/-- Single-block legitimate entropy normalized by `L` is upper bounded by `outerBound K L B`. -/
theorem blockLegitEntropy_le_outerBound {K L : ℕ} {B : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hB : 0 ≤ B) (P : CausalLegitInput K L B) :
    blockLegitEntropy hK (embedLegit P) / (L : ℝ) ≤ outerBound K L B := by
  rw [blockLegitEntropy_def, outerBound_def]
  have htraj : ∀ j < L, 0 ≤ zeroFbRem P (j + 1) ∧ 0 ≤ zeroFbRem P j - zeroFbRem P (j + 1) ∧
      zeroFbRem P j - zeroFbRem P (j + 1) ≤ B := fun j hj ↦ by
    have hsub : zeroFbRem P j - zeroFbRem P (j + 1) = ∑ s : Fin K, zeroFbHitWeight P j s := by
      simp_rw [zeroFbRem, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by linarith [zeroFbWeight_eq_add_hit P j hj s]
    exact ⟨zeroFbRem_nonneg P (j + 1),
      hsub ▸ Finset.sum_nonneg fun s _ ↦ zeroFbHitWeight_nonneg P j s,
      hsub ▸ sum_zeroFbHitWeight_le P j hj⟩
  have hdp := dp_outerBound_step_and_induction (m := L) hK hB htraj
  rw [zeroFbRem_zero, dpGreedyValue_eq_sum_outerBoundTerm hK] at hdp
  refine div_le_div_of_nonneg_right (le_trans ?_ hdp) (Nat.cast_pos.mpr hL).le
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun j _ ↦ bitCondEntropyRV_step_le hK P j

/-- Single-block causal mutual-information supremum is upper bounded by `outerBound K L B`. -/
theorem mainInfoCapacity_le_outerBound {K L : ℕ} {B : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hB : 0 ≤ B) :
    mainInfoCapacity K L B hK ≤ outerBound K L B := by
  let P0 : CausalLegitInput K L B := fun _ _ ↦ PMF.pure (zeroAllowedInput K hB)
  rw [mainInfoCapacity_def]
  exact csSup_le ⟨_, ⟨P0, rfl⟩⟩ fun _ ⟨P, hy⟩ ↦ hy ▸ blockLegitEntropy_le_outerBound hK hL hB P

/-- Operational main BBP channel capacity is upper bounded by `outerBound K L B`. -/
theorem mainChannelCapacity_le_outerBound {K L : ℕ} {B : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hB : 0 ≤ B) :
    mainChannelCapacity K L B ≤ outerBound K L B :=
  (mainChannelCapacity_le_mainInfoCapacity hK hL hB).trans
    (mainInfoCapacity_le_outerBound hK hL hB)

/-- **Theorem 1**: secrecy capacity of the BBP wiretap channel with in-block
memory and causal feedback under per-symbol input cost constraint `B` is upper bounded by
`outerBound K L B`. -/
theorem secrecyCapacity_le_outerBound {K L : ℕ} {B : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hB : 0 ≤ B) :
    secrecyCapacity K L B ≤ outerBound K L B :=
  (secrecyCapacity_le_mainInfoCapacity hK hL hB).trans
    (mainInfoCapacity_le_outerBound hK hL hB)

end

end Papers.arxiv_2508_20980

end
