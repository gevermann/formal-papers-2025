module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Philippe Chartier, Akash
   Dhasade, Tom Jurien, David Kerriou, Anne-Marie Kerrmarec, Mohammed Lemou, Franklin Tranie,
   Martijn de Vos, Milos Vujasinovic, "Practical and Private Hybrid ML Inference with Fully
   Homomorphic Encryption", arXiv:2509.01253, https://arxiv.org/abs/2509.01253. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2509_01253.ShuffleCoupling

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Privacy Amplification by Shuffling (`arXiv:2509.01253`)

This module formalizes Theorem 2 (`th:DP_amp_gen`, Section 5, `main.tex:494–497`; Appendix C,
`main.tex:890–892`) of Biswas et al., *"Practical and Private Hybrid ML Inference with Fully
Homomorphic Encryption"* (`arXiv:2509.01253`):

1. **Theorem 2 (`th:DP_amp_gen`)**: complete self-contained proof of privacy amplification by
   shuffling (Feldman–McMillan–Talwar, FOCS 2021 / SIAM J. Comput. 2022, Theorem 3.8) via the
   clones reduction, exact mixture contraction, multiplicative Chernoff and Hoeffding tail
   bounds from `CslibFrontier`, and the approximate-to-pure LDP coupling of
   `ShuffleCoupling.lean`: `amplifiedEps`, `amplifiedDelta`, `shuffle_dp_amplification`, and
   `shuffle_dp_amplification_exists`.
2. **Joint non-vacuity witness** (`shuffle_dp_amplification_nonvacuous`): concrete
   randomized-response local randomizer satisfying all hypotheses of Theorem 2 simultaneously
   with strict privacy amplification (`amplifiedEps < ε₀`).

The linear-layer model-extraction and shuffling-invariance analysis (Section 5,
`main.tex:477–486`) lives in `Papers.arxiv_2509_01253.ModelConfidentiality`.

All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2509_01253

open scoped ENNReal
open Cslib.Privacy Cslib.Probability.PMF

/-! ### Amplified privacy parameters of Theorem 2 (`th:DP_amp_gen`) -/

/-- The amplified central-DP privacy parameter `ε` from Theorem 2 (`th:DP_amp_gen`, Section 5,
`main.tex:496`):
`ln (1 + ((e^{ε₀} - 1) / (e^{ε₀} + 1)) * (8 √(e^{ε₀} ln(4/δ)) / √n + 8 e^{ε₀} / n))`. -/
noncomputable def amplifiedEps (n : ℕ) (ε₀ δ : ℝ) : ℝ :=
  Real.log (1 + ((Real.exp ε₀ - 1) / (Real.exp ε₀ + 1)) *
    (8 * Real.sqrt (Real.exp ε₀ * Real.log (4 / δ)) / Real.sqrt (n : ℝ) +
      8 * Real.exp ε₀ / (n : ℝ)))

/-- The amplified central-DP failure probability
`δ' = δ + (e^ε + 1)(e^{-ε₀}/2 + 1) n δ₀` from Theorem 2 (`th:DP_amp_gen`, Section 5,
`main.tex:495`). -/
noncomputable def amplifiedDelta (n : ℕ) (ε₀ δ₀ δ : ℝ) : ℝ :=
  δ + (Real.exp (amplifiedEps n ε₀ δ) + 1) * (Real.exp (-ε₀) / 2 + 1) * (n : ℝ) * δ₀

/-! ### Fair-coin binomial distribution and hockey-stick tail bound -/

section BinomialClones

/-- Bernoulli(`q`) coin distribution on `Bool` for `q ∈ [0, 1]`. -/
private noncomputable def coinPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  mixPMF q hq0 hq1 (PMF.pure true) (PMF.pure false)

private lemma coinPMF_true {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    coinPMF q hq0 hq1 true = ENNReal.ofReal q := by
  simp [coinPMF]

private lemma coinPMF_false {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    coinPMF q hq0 hq1 false = ENNReal.ofReal (1 - q) := by
  simp [coinPMF]

private lemma mixPMF_eq_coinPMF_bind {α : Type*} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P₀ P₁ : PMF α) :
    mixPMF q hq0 hq1 P₀ P₁ = (coinPMF q hq0 hq1).bind (fun b => if b then P₀ else P₁) := by
  ext a
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, mixPMF_apply,
    coinPMF_true, coinPMF_false]
  simp

private noncomputable def mkRealPMF {Y : Type*} (f : Y → ℝ) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : HasSum f 1) : PMF Y :=
  ⟨fun y => ENNReal.ofReal (f y), by
    have hsum : ∑' y, ENNReal.ofReal (f y) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf1.summable, hf1.tsum_eq, ENNReal.ofReal_one]
    exact hsum ▸ CompleteLattice.summable.hasSum⟩

private lemma mkRealPMF_apply {Y : Type*} (f : Y → ℝ) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : HasSum f 1) (y : Y) :
    mkRealPMF f hf0 hf1 y = ENNReal.ofReal (f y) := rfl

/-- Product of `c` independent fair Bernoulli(`1/2`) coins on `Fin c → Bool`. -/
private noncomputable def fairCoins (c : ℕ) : PMF (Fin c → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin c => coinPMF (1 / 2) (by norm_num) (by norm_num))

/-- Number of `true` entries in a bit vector `w : Fin c → Bool`. -/
private def boolCount {c : ℕ} (w : Fin c → Bool) : ℕ :=
  (Finset.univ.filter fun i => w i = true).card

/-- Symmetric binomial distribution `Bin(c, 1/2)` as the pushforward of `fairCoins c`. -/
private noncomputable def binomHalf (c : ℕ) : PMF ℕ :=
  (fairCoins c).map boolCount

private lemma fairCoins_apply (c : ℕ) (w : Fin c → Bool) :
    fairCoins c w = ENNReal.ofReal (1 / 2) ^ c := by
  rw [fairCoins, pi_apply]
  have hterm : ∀ i : Fin c,
      coinPMF (1 / 2) (by norm_num) (by norm_num) (w i) = ENNReal.ofReal (1 / 2) := by
    intro i
    cases w i
    · rw [coinPMF_false]; norm_num
    · rw [coinPMF_true]
  rw [Finset.prod_congr rfl fun i _ => hterm i]
  simp

private lemma binomHalf_apply (c k : ℕ) :
    binomHalf c k = (c.choose k : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ^ c := by
  classical
  rw [binomHalf, PMF.map_apply, tsum_fintype]
  have hsum :
      ∑ b : Fin c → Bool, (if k = boolCount b then fairCoins c b else 0) =
      ((Finset.univ.filter fun w : Fin c → Bool => boolCount w = k).card : ℝ≥0∞) *
        ENNReal.ofReal (1 / 2) ^ c := by
    calc ∑ b : Fin c → Bool, (if k = boolCount b then fairCoins c b else 0)
        = ∑ w : Fin c → Bool, (if boolCount w = k then ENNReal.ofReal (1 / 2) ^ c else 0) :=
          Finset.sum_congr rfl fun b _ => by
            rw [fairCoins_apply]
            by_cases h : boolCount b = k
            · simp [h]
            · simp [h, Ne.symm h]
      _ = ∑ _w ∈ Finset.univ.filter (fun w : Fin c → Bool => boolCount w = k),
            ENNReal.ofReal (1 / 2) ^ c := by rw [Finset.sum_filter]
      _ = ((Finset.univ.filter fun w : Fin c → Bool => boolCount w = k).card : ℝ≥0∞) *
            ENNReal.ofReal (1 / 2) ^ c := by rw [Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (hsum.trans ?_)
  · by_cases h : k = boolCount b <;> simp [h]
  congr 2
  have hbij :
      (Finset.univ.filter fun w : Fin c → Bool => boolCount w = k).card =
      ((Finset.univ : Finset (Fin c)).powersetCard k).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter fun i => w i = true) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w₁ _ w₂ _ heq
      funext i
      have hi : i ∈ Finset.univ.filter (fun j => w₁ j = true) ↔
          i ∈ Finset.univ.filter (fun j => w₂ j = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
    · intro S hS
      refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hfilt : Finset.univ.filter (fun i => decide (i ∈ S) = true) = S := by
          ext i; simp
        rw [boolCount, hfilt, (Finset.mem_powersetCard.mp hS).2]
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Hockey-stick divergence between `Bin(c, 1/2) + 1` and `Bin(c, 1/2)` at factor `1 + τ`,
controlled by the one-sided Hoeffding bound `Cslib.Probability.PMF.pi_sum_ge_mean_add`. -/
private lemma hockeyStick_binomHalf_succ_le (c : ℕ) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (htc : 2 * (2 + τ) * t ≤ τ * (c : ℝ) - 2) :
    hockeyStick (ENNReal.ofReal (1 + τ)) ((binomHalf c).map (· + 1)) (binomHalf c) ≤
      ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (c : ℝ))) := by
  classical
  have hshift_zero : ((binomHalf c).map (· + 1)) 0 = 0 := by
    rw [PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun k => by simp
  have hshift_succ (k : ℕ) : ((binomHalf c).map (· + 1)) (k + 1) = binomHalf c k := by
    rw [PMF.map_apply, tsum_eq_single k]
    · simp
    · intro j hj
      simp [hj.symm]
  have hbinom_gt : ∀ k : ℕ, c < k → binomHalf c k = 0 := fun k hk => by
    rw [binomHalf_apply, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul]
  rw [hockeyStick]
  have hsplit_zero :
      ∑' a : ℕ, (((binomHalf c).map (· + 1)) a - ENNReal.ofReal (1 + τ) * binomHalf c a) =
      ∑' k : ℕ, (binomHalf c k - ENNReal.ofReal (1 + τ) * binomHalf c (k + 1)) := by
    have hL :
        ∑' a : ℕ, (((binomHalf c).map (· + 1)) a - ENNReal.ofReal (1 + τ) * binomHalf c a) =
        ∑ a ∈ Finset.range (c + 2),
          (((binomHalf c).map (· + 1)) a - ENNReal.ofReal (1 + τ) * binomHalf c a) := by
      refine tsum_eq_sum fun a ha => ?_
      have hge : c + 2 ≤ a := by simpa [Finset.mem_range] using ha
      have ha_eq : a = (a - 1) + 1 := by omega
      rw [ha_eq, hshift_succ, hbinom_gt (a - 1) (by omega), zero_tsub]
    have hR :
        ∑' k : ℕ, (binomHalf c k - ENNReal.ofReal (1 + τ) * binomHalf c (k + 1)) =
        ∑ k ∈ Finset.range (c + 1),
          (binomHalf c k - ENNReal.ofReal (1 + τ) * binomHalf c (k + 1)) := by
      refine tsum_eq_sum fun k hk => ?_
      have hge : c + 1 ≤ k := by simpa [Finset.mem_range] using hk
      rw [hbinom_gt k (by omega), zero_tsub]
    rw [hL, hR, Finset.sum_range_succ', hshift_zero, zero_tsub, add_zero]
    exact Finset.sum_congr rfl fun k _ => by rw [hshift_succ]
  rw [hsplit_zero]
  -- Pointwise: terms with `k < c / 2 + t` vanish identically by the binomial ratio identity
  have hpt : ∀ k : ℕ,
      binomHalf c k - ENNReal.ofReal (1 + τ) * binomHalf c (k + 1) ≤
      if (c : ℝ) / 2 + t ≤ (k : ℝ) then binomHalf c k else 0 := by
    intro k
    split_ifs with hge
    · exact tsub_le_self
    · push Not at hge
      rw [nonpos_iff_eq_zero, tsub_eq_zero_iff_le, binomHalf_apply, binomHalf_apply, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rcases lt_or_ge k c with hkc | hck
      · have hratio : ((c.choose k : ℕ) : ℝ) ≤ (1 + τ) * ((c.choose (k + 1) : ℕ) : ℝ) := by
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hchoose : ((c.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) =
              ((c.choose k : ℕ) : ℝ) * ((c : ℝ) - (k : ℝ)) := by
            have hnat := Nat.choose_succ_right_eq c k
            have hcast : ((c.choose (k + 1) * (k + 1) : ℕ) : ℝ) =
                ((c.choose k * (c - k) : ℕ) : ℝ) := by exact_mod_cast hnat
            push_cast [Nat.cast_sub hkc.le] at hcast
            exact hcast
          have hlin : (k : ℝ) + 1 ≤ (1 + τ) * ((c : ℝ) - (k : ℝ)) := by nlinarith
          have hmul : ((c.choose k : ℕ) : ℝ) * ((k : ℝ) + 1) ≤
              (1 + τ) * ((c.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) := by
            calc ((c.choose k : ℕ) : ℝ) * ((k : ℝ) + 1)
                ≤ ((c.choose k : ℕ) : ℝ) * ((1 + τ) * ((c : ℝ) - (k : ℝ))) :=
                  mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg _)
              _ = (1 + τ) * (((c.choose k : ℕ) : ℝ) * ((c : ℝ) - (k : ℝ))) := by ring
              _ = (1 + τ) * (((c.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1)) := by rw [← hchoose]
              _ = (1 + τ) * ((c.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) := by ring
          exact le_of_mul_le_mul_right hmul hk1_pos
        have hcast_eq : ∀ n : ℕ, (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := fun n => by
          rw [ENNReal.ofReal_natCast]
        rw [hcast_eq, hcast_eq, ← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_le_ofReal hratio
      · -- If `c ≤ k`, then `k < c / 2 + t` contradicts `2 (2 + τ) t ≤ τ c - 2`
        exfalso
        have : (c : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hck
        nlinarith
  have hsum_le :
      ∑' k : ℕ, (binomHalf c k - ENNReal.ofReal (1 + τ) * binomHalf c (k + 1)) ≤
      (binomHalf c).toOuterMeasure {k : ℕ | (c : ℝ) / 2 + t ≤ (k : ℝ)} := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun k => ?_
    simpa [Set.indicator] using hpt k
  refine hsum_le.trans ?_
  -- Express as a `fairCoins c` tail event and apply CslibFrontier's Hoeffding bound
  have hevent :
      (binomHalf c).toOuterMeasure {k : ℕ | (c : ℝ) / 2 + t ≤ (k : ℝ)} =
      (fairCoins c).toOuterMeasure
        {w : Fin c → Bool | (c : ℝ) / 2 + t ≤ ∑ i : Fin c, if w i then (1 : ℝ) else 0} := by
    rw [binomHalf, PMF.toOuterMeasure_map_apply]
    congr 1
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, boolCount]
    have hcard :
        ((Finset.univ.filter fun i : Fin c => w i = true).card : ℝ) =
        ∑ i : Fin c, if w i then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard]
  rw [hevent]
  let score : Fin c → Bool → ℝ := fun _ b => if b then (1 : ℝ) else 0
  have hmean :
      (∑ i : Fin c, ∑ a : Bool,
        (coinPMF (1 / 2) (by norm_num) (by norm_num) a).toReal * score i a) =
      (c : ℝ) / 2 := by
    have hcoord (i : Fin c) :
        (∑ a : Bool, (coinPMF (1 / 2) (by norm_num) (by norm_num) a).toReal * score i a) =
          1 / 2 := by
      rw [Fintype.sum_bool]
      simp [score, coinPMF_true, coinPMF_false]
    simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add
    (p := fun _ : Fin c => coinPMF (1 / 2) (by norm_num) (by norm_num))
    score (bound := 1) (ε := t) zero_le_one
    (fun _ a _ => by cases a <;> simp [score]) ht
  rw [hmean, Fintype.card_fin, one_pow, mul_one] at hhoeff
  have hne_top :
      (fairCoins c).toOuterMeasure
        {w : Fin c → Bool | (c : ℝ) / 2 + t ≤ ∑ i : Fin c, if w i then (1 : ℝ) else 0} ≠ ⊤ :=
    toOuterMeasure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal hhoeff

/-! ### Analytic threshold bounds for the clones concentration -/

private lemma clones_analytic_bounds {n : ℕ} (hn_pos : 0 < n) {ε₀ δ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcond : ε₀ ≤ Real.log ((n : ℝ) / (16 * Real.log (2 / δ)))) :
    let p := Real.exp (-ε₀)
    let μ := ((n - 1 : ℕ) : ℝ) * p
    let τ := 8 * Real.sqrt (Real.exp ε₀ * Real.log (4 / δ)) / Real.sqrt (n : ℝ) +
      8 * Real.exp ε₀ / (n : ℝ)
    12 ≤ n ∧
    Real.exp (-((2 / 5 : ℝ) ^ 2 * μ / 2)) ≤ δ / 2 ∧
    ∀ c : ℕ, (1 - 2 / 5 : ℝ) * μ < (c : ℝ) →
      let t := Real.sqrt ((c : ℝ) * Real.log (2 / δ) / 2)
      0 ≤ t ∧ 2 * (2 + τ) * t ≤ τ * (c : ℝ) - 2 ∧ Real.exp (-2 * t ^ 2 / (c : ℝ)) ≤ δ / 2 := by
  intro p μ τ
  set L₂ : ℝ := Real.log (2 / δ)
  set L₄ : ℝ := Real.log (4 / δ)
  have h2δ : (2 : ℝ) ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hL2_ge : Real.log 2 ≤ L₂ := Real.log_le_log (by norm_num) h2δ
  have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL2_pos : 0 < L₂ := by linarith
  have hL2_le_L4 : L₂ ≤ L₄ := Real.log_le_log (by positivity) (by
    rw [div_le_div_iff_of_pos_right hδ0]; norm_num)
  have hL4_pos : 0 < L₄ := lt_of_lt_of_le hL2_pos hL2_le_L4
  have h16L2_pos : 0 < 16 * L₂ := by positivity
  have harg_pos : 0 < (n : ℝ) / (16 * L₂) := div_pos (Nat.cast_pos.mpr hn_pos) h16L2_pos
  have hexp_le : Real.exp ε₀ ≤ (n : ℝ) / (16 * L₂) := by
    calc Real.exp ε₀ ≤ Real.exp (Real.log ((n : ℝ) / (16 * L₂))) := Real.exp_le_exp.mpr hcond
      _ = (n : ℝ) / (16 * L₂) := Real.exp_log harg_pos
  set lam : ℝ := (n : ℝ) * p
  have hlam_ge : 16 * L₂ ≤ lam := by
    have hmul := (le_div_iff₀ h16L2_pos).mp hexp_le
    have hpE : Real.exp ε₀ * p = 1 := by
      dsimp only [p]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : 16 * L₂ * (Real.exp ε₀ * p) ≤ (n : ℝ) * p := by
      calc 16 * L₂ * (Real.exp ε₀ * p) = Real.exp ε₀ * (16 * L₂) * p := by ring
        _ ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    rw [hpE, mul_one] at h1
    exact h1
  have hp_le1 : p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hn12 : 12 ≤ n := by
    have h1 : (11 : ℝ) < (n : ℝ) := by
      have : lam ≤ (n : ℝ) := by
        dsimp only [lam]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have h2 : (11 : ℕ) < n := by exact_mod_cast h1
    omega
  have hμ_ge : (11 / 12 : ℝ) * lam ≤ μ := by
    have hnR : (12 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn12
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    dsimp only [μ, lam]
    rw [hsub]
    have hp0 : 0 ≤ p := (Real.exp_pos _).le
    nlinarith
  refine ⟨hn12, ?_, ?_⟩
  · -- Chernoff tail bound: `(2/5)^2 * μ / 2 ≥ L₂`
    have hexp_arg : -((2 / 5 : ℝ) ^ 2 * μ / 2) ≤ -L₂ := by nlinarith
    calc Real.exp (-((2 / 5 : ℝ) ^ 2 * μ / 2))
        ≤ Real.exp (-L₂) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp L₂)⁻¹ := Real.exp_neg L₂
      _ = (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := by field_simp [hδ0.ne']
  · -- Hoeffding tail bound for `c > (3/5) * μ`
    intro c hc t
    have hc_ge_lam : (11 / 20 : ℝ) * lam ≤ (c : ℝ) := by linarith
    have hc_pos : 0 < (c : ℝ) := by linarith
    have hc_ge_8L2 : 8 * L₂ ≤ (c : ℝ) := by linarith
    have hlam_pos : 0 < lam := by linarith
    have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    -- Rewrite `τ` in terms of `lam`
    have hτ_eq : τ = 8 * Real.sqrt (L₄ / lam) + 8 / lam := by
      dsimp only [τ, lam, p]
      change 8 * Real.sqrt (Real.exp ε₀ * L₄) / Real.sqrt (n : ℝ) +
          8 * Real.exp ε₀ / (n : ℝ) =
        8 * Real.sqrt (L₄ / ((n : ℝ) * Real.exp (-ε₀))) + 8 / ((n : ℝ) * Real.exp (-ε₀))
      have hdiv1 : Real.exp ε₀ / (n : ℝ) = 1 / ((n : ℝ) * Real.exp (-ε₀)) := by
        rw [Real.exp_neg]; field_simp [hnR_pos.ne', (Real.exp_pos ε₀).ne']
      have hdiv2 : Real.sqrt (Real.exp ε₀ * L₄) / Real.sqrt (n : ℝ) =
          Real.sqrt (L₄ / ((n : ℝ) * Real.exp (-ε₀))) := by
        rw [← Real.sqrt_div (by positivity)]
        congr 1
        rw [Real.exp_neg]; field_simp [hnR_pos.ne', (Real.exp_pos ε₀).ne']
      rw [mul_div_assoc, hdiv2]
      have h8 : 8 * Real.exp ε₀ / (n : ℝ) = 8 / ((n : ℝ) * Real.exp (-ε₀)) := by
        calc 8 * Real.exp ε₀ / (n : ℝ) = 8 * (Real.exp ε₀ / (n : ℝ)) := by ring
          _ = 8 * (1 / ((n : ℝ) * Real.exp (-ε₀))) := by rw [hdiv1]
          _ = 8 / ((n : ℝ) * Real.exp (-ε₀)) := by ring
      rw [h8]
    have h2t_eq : 2 * t = Real.sqrt (2 * (c : ℝ) * L₂) := by
      dsimp only [t]
      have h2 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      conv_lhs => arg 1; rw [h2]
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    have hsqrt_le_half : Real.sqrt (2 * (c : ℝ) * L₂) ≤ (c : ℝ) / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hterm1 : 2 * Real.sqrt (2 * (c : ℝ) * L₂) ≤ 4 * Real.sqrt (L₄ / lam) * (c : ℝ) := by
      have hL2_L4 : Real.sqrt (L₂ / lam) ≤ Real.sqrt (L₄ / lam) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hL2_le_L4 hlam_pos.le)
      have hsq : 2 * Real.sqrt (2 * (c : ℝ) * L₂) ≤ 4 * Real.sqrt (L₂ / lam) * (c : ℝ) := by
        have hLHS_nn : 0 ≤ 2 * Real.sqrt (2 * (c : ℝ) * L₂) := by positivity
        have hRHS_nn : 0 ≤ 4 * Real.sqrt (L₂ / lam) * (c : ℝ) := by positivity
        rw [← sq_le_sq₀ hLHS_nn hRHS_nn]
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
          Real.sq_sqrt (by positivity)]
        have hclear : (4 : ℝ) ^ 2 * (L₂ / lam) * (c : ℝ) ^ 2 =
            16 * L₂ * (c : ℝ) ^ 2 / lam := by ring
        rw [hclear, le_div_iff₀ hlam_pos]
        nlinarith [mul_pos hc_pos hL2_pos]
      calc 2 * Real.sqrt (2 * (c : ℝ) * L₂)
          ≤ 4 * Real.sqrt (L₂ / lam) * (c : ℝ) := hsq
        _ ≤ 4 * Real.sqrt (L₄ / lam) * (c : ℝ) := by nlinarith
    have hterm2 : (2 : ℝ) ≤ (4 / lam) * (c : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam_pos]
      linarith
    have hτ_nn : 0 ≤ τ := by
      rw [hτ_eq]; positivity
    have hkey : 2 * (2 + τ) * t ≤ τ * (c : ℝ) - 2 := by
      have hmain : 2 + 2 * Real.sqrt (2 * (c : ℝ) * L₂) ≤
          τ * ((c : ℝ) - Real.sqrt (2 * (c : ℝ) * L₂)) := by
        calc 2 + 2 * Real.sqrt (2 * (c : ℝ) * L₂)
            ≤ (4 / lam) * (c : ℝ) + 4 * Real.sqrt (L₄ / lam) * (c : ℝ) := add_le_add hterm2 hterm1
          _ = τ * ((c : ℝ) / 2) := by rw [hτ_eq]; ring
          _ ≤ τ * ((c : ℝ) - Real.sqrt (2 * (c : ℝ) * L₂)) :=
              mul_le_mul_of_nonneg_left (by linarith) hτ_nn
      calc 2 * (2 + τ) * t = (2 + τ) * (2 * t) := by ring
        _ = (2 + τ) * Real.sqrt (2 * (c : ℝ) * L₂) := by rw [h2t_eq]
        _ ≤ τ * (c : ℝ) - 2 := by linarith
    refine ⟨Real.sqrt_nonneg _, hkey, ?_⟩
    have htsq : t ^ 2 = (c : ℝ) * L₂ / 2 := Real.sq_sqrt (by positivity)
    have hexp_eq : -2 * t ^ 2 / (c : ℝ) = -L₂ := by
      rw [htsq]; field_simp [hc_pos.ne']
    rw [hexp_eq, Real.exp_neg, Real.exp_log (by positivity)]
    exact (by field_simp [hδ0.ne'] : (2 / δ)⁻¹ = δ / 2).le

/-! ### Clones reduction for pure-mixture distributions -/

/-- Active slots `{0} ∪ {i.succ | s i = true}` for a clone indicator mask `s : Fin m → Bool`. -/
private def activeSet {m : ℕ} (s : Fin m → Bool) : Finset (Fin (m + 1)) :=
  insert 0 ((Finset.univ.filter fun i : Fin m => s i = true).map
    ⟨Fin.succ, Fin.succ_injective m⟩)

/-- Rank of `idx` inside `activeSet s`: number of strictly smaller active slots. -/
private def activeRank {m : ℕ} (s : Fin m → Bool) (idx : Fin (m + 1)) : ℕ :=
  ((activeSet s).filter (· < idx)).card

private lemma activeSet_card {m : ℕ} (s : Fin m → Bool) :
    (activeSet s).card = boolCount s + 1 := by
  unfold activeSet boolCount
  rw [Finset.card_insert_of_notMem, Finset.card_map]
  simp

private lemma activeSet_filter_rank_card {m : ℕ} (s : Fin m → Bool) {a : ℕ}
    (ha : a ≤ (activeSet s).card) :
    ((activeSet s).filter fun idx => activeRank s idx < a).card = a := by
  set S := activeSet s
  let e : Fin S.card ↪o Fin (m + 1) := S.orderEmbOfFin rfl
  have hrank (k : Fin S.card) : activeRank s (e k) = k.1 := by
    unfold activeRank
    change (S.filter (· < e k)).card = k.1
    have heq : S.filter (· < e k) = (Finset.univ.filter (· < k)).map e.toEmbedding := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨hxS, hxlt⟩
        have hmem_range : x ∈ Set.range e := by
          simpa [e, S] using hxS
        rcases hmem_range with ⟨j, rfl⟩
        exact ⟨j, e.lt_iff_lt.mp hxlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem S rfl j, e.lt_iff_lt.mpr hj⟩
    rw [heq, Finset.card_map]
    have hfin : (Finset.univ.filter fun j : Fin S.card => j < k).card = k.1 := by
      have hbij :
          (Finset.univ.filter fun j : Fin S.card => j < k).card = (Finset.range k.1).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro n hn
          have hn' := Finset.mem_range.mp hn
          exact ⟨⟨n, lt_trans hn' k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    exact hfin
  have hmap :
      S.filter (fun idx => activeRank s idx < a) =
      (Finset.univ.filter fun k : Fin S.card => k.1 < a).map e.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hxS, hlt⟩
      have hmem_range : x ∈ Set.range e := by simpa [e, S] using hxS
      rcases hmem_range with ⟨k, rfl⟩
      rw [hrank] at hlt
      exact ⟨k, hlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S rfl k, by rwa [hrank]⟩
  rw [hmap, Finset.card_map]
  have hbij : (Finset.univ.filter fun k : Fin S.card => k.1 < a).card = (Finset.range a).card := by
    refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro n hn
      have hn' := Finset.mem_range.mp hn
      exact ⟨⟨n, lt_of_lt_of_le hn' ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Canonical slot-distribution template used by the clones Markov kernel `K (s, a)`: the
first `a` active slots draw from `η₀`, the remaining active slots draw from `η₁`, and every
inactive slot `i.succ` draws from `lam i`. -/
private noncomputable def slotDist {Y : Type*} {m : ℕ} (η₀ η₁ : PMF Y) (lam : Fin m → PMF Y)
    (s : Fin m → Bool) (a : ℕ) : Fin (m + 1) → PMF Y :=
  Fin.cases
    (if 0 < a then η₀ else η₁)
    (fun i => if s i then (if activeRank s i.succ < a then η₀ else η₁) else lam i)

/-- Any configuration of `(b₀, w)` with `a` total draws from `η₀` among the active slots is a
coordinate permutation of `slotDist η₀ η₁ lam s a`. -/
private lemma exists_perm_slotDist {Y : Type*} {m : ℕ} (η₀ η₁ : PMF Y) (lam : Fin m → PMF Y)
    (s : Fin m → Bool) (b₀ : Bool) (w : Fin m → Bool) :
    let a : ℕ := (if b₀ then 1 else 0) +
      (Finset.univ.filter fun i : Fin m => s i = true ∧ w i = true).card
    let d : Fin (m + 1) → PMF Y :=
      Fin.cases (if b₀ then η₀ else η₁)
        (fun i => if s i then (if w i then η₀ else η₁) else lam i)
    ∃ τ : Equiv.Perm (Fin (m + 1)), d ∘ τ = slotDist η₀ η₁ lam s a := by
  classical
  intro a d
  set S : Finset (Fin (m + 1)) := activeSet s
  let isZeroSlot : Fin (m + 1) → Bool := Fin.cases b₀ (fun i => s i && w i)
  let A_src : Finset (Fin (m + 1)) := S.filter fun idx => isZeroSlot idx = true
  let A_dst : Finset (Fin (m + 1)) := S.filter fun idx => activeRank s idx < a
  have hAsrc_card : A_src.card = a := by
    let tailSet : Finset (Fin (m + 1)) :=
      (Finset.univ.filter fun i : Fin m => s i = true ∧ w i = true).map
        ⟨Fin.succ, Fin.succ_injective m⟩
    have h0not : (0 : Fin (m + 1)) ∉ tailSet := by simp [tailSet]
    have hAeq : A_src = if b₀ then insert 0 tailSet else tailSet := by
      ext idx
      refine Fin.cases ?_ (fun i => ?_) idx
      · cases b₀ <;> simp [A_src, S, activeSet, isZeroSlot, tailSet]
      · cases b₀ <;> simp [A_src, S, activeSet, isZeroSlot, tailSet]
    rw [hAeq]
    cases b₀
    · simp [tailSet, a]
    · simp [tailSet, a, Finset.card_insert_of_notMem h0not, add_comm]
  have ha_le : a ≤ S.card := by
    rw [← hAsrc_card]
    exact Finset.card_le_card (Finset.filter_subset _ S)
  have hAdst_card : A_dst.card = a := activeSet_filter_rank_card s ha_le
  have hBsrc_card : (S \ A_src).card = (S \ A_dst).card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ S),
      Finset.card_sdiff_of_subset (Finset.filter_subset _ S), hAsrc_card, hAdst_card]
  have eA : {x // x ∈ A_dst} ≃ {x // x ∈ A_src} :=
    Fintype.equivOfCardEq (by simp [hAdst_card, hAsrc_card])
  have eB : {x // x ∈ S \ A_dst} ≃ {x // x ∈ S \ A_src} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hBsrc_card])
  let fwd (idx : Fin (m + 1)) : Fin (m + 1) :=
    if hA : idx ∈ A_dst then (eA ⟨idx, hA⟩).1
    else if hS : idx ∈ S then (eB ⟨idx, Finset.mem_sdiff.mpr ⟨hS, hA⟩⟩).1
    else idx
  let bwd (idx : Fin (m + 1)) : Fin (m + 1) :=
    if hA : idx ∈ A_src then (eA.symm ⟨idx, hA⟩).1
    else if hS : idx ∈ S then (eB.symm ⟨idx, Finset.mem_sdiff.mpr ⟨hS, hA⟩⟩).1
    else idx
  have hleft : Function.LeftInverse bwd fwd := by
    intro idx
    by_cases hA : idx ∈ A_dst
    · have hfwd : fwd idx = (eA ⟨idx, hA⟩).1 := by simp [fwd, hA]
      have hmem : (eA ⟨idx, hA⟩).1 ∈ A_src := (eA ⟨idx, hA⟩).2
      rw [hfwd]
      simp [bwd, hmem]
    · by_cases hS : idx ∈ S
      · have hfwd : fwd idx = (eB ⟨idx, Finset.mem_sdiff.mpr ⟨hS, hA⟩⟩).1 := by
          simp [fwd, hA, hS]
        have hmem : (eB ⟨idx, Finset.mem_sdiff.mpr ⟨hS, hA⟩⟩).1 ∈ S \ A_src :=
          (eB ⟨idx, Finset.mem_sdiff.mpr ⟨hS, hA⟩⟩).2
        rcases Finset.mem_sdiff.mp hmem with ⟨hS', hnA'⟩
        rw [hfwd]
        simp [bwd, hS', hnA']
      · have hfwd : fwd idx = idx := by simp [fwd, hA, hS]
        have hnA : idx ∉ A_src := fun h => hS (Finset.mem_filter.mp h).1
        rw [hfwd]
        simp [bwd, hnA, hS]
  have hright : Function.RightInverse bwd fwd := by
    intro idx
    by_cases hA : idx ∈ A_src
    · have hbwd : bwd idx = (eA.symm ⟨idx, hA⟩).1 := by simp [bwd, hA]
      have hmem : (eA.symm ⟨idx, hA⟩).1 ∈ A_dst := (eA.symm ⟨idx, hA⟩).2
      rw [hbwd]
      simp [fwd, hmem]
    · by_cases hS : idx ∈ S
      · have hbwd : bwd idx = (eB.symm ⟨idx, Finset.mem_sdiff.mpr ⟨hS, hA⟩⟩).1 := by
          simp [bwd, hA, hS]
        have hmem : (eB.symm ⟨idx, Finset.mem_sdiff.mpr ⟨hS, hA⟩⟩).1 ∈ S \ A_dst :=
          (eB.symm ⟨idx, Finset.mem_sdiff.mpr ⟨hS, hA⟩⟩).2
        rcases Finset.mem_sdiff.mp hmem with ⟨hS', hnA'⟩
        rw [hbwd]
        simp [fwd, hS', hnA']
      · have hbwd : bwd idx = idx := by simp [bwd, hA, hS]
        have hnA : idx ∉ A_dst := fun h => hS (Finset.mem_filter.mp h).1
        rw [hbwd]
        simp [fwd, hnA, hS]
  let τ : Equiv.Perm (Fin (m + 1)) := ⟨fwd, bwd, hleft, hright⟩
  have hd_on_S : ∀ x ∈ S, d x = if x ∈ A_src then η₀ else η₁ := by
    intro x hx
    refine Fin.cases ?_ (fun i => ?_) x hx
    · intro _
      cases b₀ <;> simp [d, A_src, isZeroSlot, S, activeSet]
    · intro hiS
      have hsi : s i = true := by
        simpa [S, activeSet] using hiS
      cases hwi : w i <;> simp [d, A_src, isZeroSlot, hiS, hsi, hwi]
  have hslot_on_S : ∀ x ∈ S, slotDist η₀ η₁ lam s a x = if x ∈ A_dst then η₀ else η₁ := by
    intro x hx
    refine Fin.cases ?_ (fun i => ?_) x hx
    · intro _
      have hr0 : activeRank s 0 = 0 := by simp [activeRank]
      simp [slotDist, A_dst, S, activeSet, hr0]
    · intro hiS
      have hsi : s i = true := by simpa [S, activeSet] using hiS
      simp [slotDist, A_dst, hiS, hsi]
  refine ⟨τ, ?_⟩
  funext idx
  change d (fwd idx) = slotDist η₀ η₁ lam s a idx
  by_cases hS : idx ∈ S
  · rw [hslot_on_S idx hS]
    by_cases hA : idx ∈ A_dst
    · have hfwd : fwd idx = (eA ⟨idx, hA⟩).1 := by simp [fwd, hA]
      have hmem : (eA ⟨idx, hA⟩).1 ∈ A_src := (eA ⟨idx, hA⟩).2
      rw [hfwd, hd_on_S _ (Finset.mem_filter.mp hmem).1]
      simp [hA, hmem]
    · have hfwd : fwd idx = (eB ⟨idx, Finset.mem_sdiff.mpr ⟨hS, hA⟩⟩).1 := by
        simp [fwd, hA, hS]
      have hmem : (eB ⟨idx, Finset.mem_sdiff.mpr ⟨hS, hA⟩⟩).1 ∈ S \ A_src :=
        (eB ⟨idx, Finset.mem_sdiff.mpr ⟨hS, hA⟩⟩).2
      rcases Finset.mem_sdiff.mp hmem with ⟨hS', hnA'⟩
      rw [hfwd, hd_on_S _ hS']
      simp [hA, hnA']
  · have hnA : idx ∉ A_dst := fun h => hS (Finset.mem_filter.mp h).1
    have hfwd : fwd idx = idx := by simp [fwd, hnA, hS]
    rw [hfwd]
    refine Fin.cases ?_ (fun i => ?_) idx hS
    · intro h0; exfalso; exact h0 (by simp [S, activeSet])
    · intro hi
      have hsi : s i = false := by
        cases h : s i
        · rfl
        · exfalso; exact hi (by simp [S, activeSet, h])
      simp [d, slotDist, hsi]

/-- Pulling coordinatewise `Bool`-indexed mixtures out of `indepTuple` into a `PMF.pi` bind. -/
private lemma indepTuple_bind_bool {Y : Type*} {m : ℕ}
    (q : Fin m → PMF Bool) (L : Fin m → Bool → PMF Y) :
    indepTuple (fun i => (q i).bind (L i)) =
      (Cslib.Probability.PMF.pi q).bind fun s => indepTuple (fun i => L i (s i)) := by
  ext y
  rw [indepTuple_apply, PMF.bind_apply, tsum_fintype]
  simp_rw [PMF.bind_apply, tsum_fintype, pi_apply, indepTuple_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum fun i b => q i b * L i b (y i)

/-- Pushing forward `fairCoins m` by counting `true` entries on a subset `S = {i | s i = true}`
yields `binomHalf (boolCount s)`. -/
private lemma fairCoins_map_filter_count {m : ℕ} (s : Fin m → Bool) :
    (fairCoins m).map
        (fun w => (Finset.univ.filter fun i : Fin m => s i = true ∧ w i = true).card) =
      binomHalf (boolCount s) := by
  classical
  set c := boolCount s
  let T : Finset (Fin m) := Finset.univ.filter fun i : Fin m => s i = true
  have hTcard : T.card = c := rfl
  let e : Fin c ≃ {i : Fin m // i ∈ T} := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  -- Projection `proj : (Fin m → Bool) → (Fin c → Bool)` pushes `fairCoins m` to `fairCoins c`
  let proj : (Fin m → Bool) → (Fin c → Bool) := fun w j => w (e j).1
  have hproj : (fairCoins m).map proj = fairCoins c := by
    ext u
    rw [PMF.map_apply, tsum_fintype, fairCoins_apply]
    have hsum :
        ∑ w : Fin m → Bool, (if proj w = u then ENNReal.ofReal (1 / 2) ^ m else 0) =
        ((Finset.univ.filter fun w : Fin m → Bool => proj w = u).card : ℝ≥0∞) *
          ENNReal.ofReal (1 / 2) ^ m := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine (Finset.sum_congr rfl fun b _ => ?_).trans (hsum.trans ?_)
    · rw [fairCoins_apply]
      by_cases h : proj b = u
      · simp [h]
      · simp [h, Ne.symm h]
    have hcard :
        (Finset.univ.filter fun w : Fin m → Bool => proj w = u).card = 2 ^ (m - c) := by
      let comp : Finset (Fin m) := Finset.univ \ T
      have hcomp_card : comp.card = m - c := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
          Fintype.card_fin, hTcard]
      have hbij :
          (Finset.univ.filter fun w : Fin m → Bool => proj w = u).card =
          Fintype.card ({i : Fin m // i ∈ comp} → Bool) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun w _ i => w i.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro w₁ hw₁ w₂ hw₂ heq
          have hp1 := (Finset.mem_filter.mp hw₁).2
          have hp2 := (Finset.mem_filter.mp hw₂).2
          funext i
          by_cases hi : i ∈ T
          · have h1 := congrFun hp1 (e.symm ⟨i, hi⟩)
            have h2 := congrFun hp2 (e.symm ⟨i, hi⟩)
            simp only [proj, Equiv.apply_symm_apply] at h1 h2
            exact h1.trans h2.symm
          · exact congrFun heq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
        · intro g _
          let w : Fin m → Bool := fun i =>
            if hi : i ∈ T then u (e.symm ⟨i, hi⟩)
            else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
          refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · funext j
            simp [proj, w, (e j).2]
          · funext ⟨i, hi⟩
            have hnotT : i ∉ T := (Finset.mem_sdiff.mp hi).2
            simp [w, hnotT]
      rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcomp_card]
    have hc_le_m : c ≤ m := by
      have : T.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ T
      simpa [hTcard] using this
    rw [hcard]
    have hsplit : m = (m - c) + c := (Nat.sub_add_cancel hc_le_m).symm
    conv_lhs => arg 2; rw [hsplit, pow_add]
    rw [← mul_assoc]
    have hcancel : ((2 ^ (m - c) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ^ (m - c) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      have h2half : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [h2half, one_pow]
    rw [hcancel, one_mul]
  have hcomp :
      (fun w : Fin m → Bool =>
        (Finset.univ.filter fun i : Fin m => s i = true ∧ w i = true).card) =
      boolCount ∘ proj := by
    funext w
    change (Finset.univ.filter fun i : Fin m => s i = true ∧ w i = true).card =
      (Finset.univ.filter fun j : Fin c => w (e j).1 = true).card
    symm
    refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hT := (Finset.mem_filter.mp (e j).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hj'⟩
    · intro j₁ _ j₂ _ heq
      exact e.injective (Subtype.ext heq)
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hsi, hwi⟩
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩
      refine ⟨e.symm ⟨i, hiT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [hwi]
      · simp
  rw [hcomp, ← PMF.map_comp, hproj, binomHalf]

/-- **Pure-mixture clones theorem** (Feldman–McMillan–Talwar Theorem 3.2): if `ν₀, ν₁` are
`(ε₀, 0)`-indistinguishable (`ε₀ > 0`) and each `ν_rest i` exceeds `(e^{-ε₀} / 2)(ν₀ + ν₁)`,
then under the threshold condition `ε₀ ≤ ln (n / (16 ln (2 / δ)))` (with `n = m + 1`), the
shuffled distributions have hockey-stick divergence at most `δ` at factor `exp (amplifiedEps)`. -/
private lemma hockeyStick_shuffle_pure_clones_le {Y : Type*} {m : ℕ} {ε₀ δ : ℝ}
    (hε₀ : 0 < ε₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcond : ε₀ ≤ Real.log (((m + 1 : ℕ) : ℝ) / (16 * Real.log (2 / δ))))
    (ν₀ ν₁ : PMF Y) (ν_rest : Fin m → PMF Y)
    (h01 : ∀ y, ν₀ y ≤ ENNReal.ofReal (Real.exp ε₀) * ν₁ y)
    (h10 : ∀ y, ν₁ y ≤ ENNReal.ofReal (Real.exp ε₀) * ν₀ y)
    (hrest : ∀ i y, ENNReal.ofReal (Real.exp (-ε₀) / 2) * (ν₀ y + ν₁ y) ≤ ν_rest i y) :
    hockeyStick (ENNReal.ofReal (Real.exp (amplifiedEps (m + 1) ε₀ δ)))
      (shufflePMF (indepTuple (Fin.cons ν₀ ν_rest)))
      (shufflePMF (indepTuple (Fin.cons ν₁ ν_rest))) ≤ ENNReal.ofReal δ := by
  set p : ℝ := Real.exp (-ε₀)
  have hp_pos : 0 < p := Real.exp_pos _
  have hp_lt1 : p < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mp_pos : 0 < 1 - p := by linarith
  have hE_pos : 0 < Real.exp ε₀ := Real.exp_pos _
  have hEp1_pos : 0 < Real.exp ε₀ + 1 := by linarith
  have hpE : p * Real.exp ε₀ = 1 := by
    dsimp only [p]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- Helper: real-valued mass sum of any PMF
  have htoReal_sum : ∀ μ : PMF Y, HasSum (fun y => (μ y).toReal) 1 := fun μ => by
    have hne : ∑' y, μ y ≠ ⊤ := by rw [μ.tsum_coe]; exact ENNReal.one_ne_top
    have hval : ∑' y, (μ y).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun y => PMF.apply_ne_top μ y), μ.tsum_coe, ENNReal.toReal_one]
    exact hval ▸ (ENNReal.summable_toReal hne).hasSum
  -- Construct residual distributions `η₀`, `η₁`, and `lam i`
  have h01_real : ∀ y, p * (ν₁ y).toReal ≤ (ν₀ y).toReal := fun y => by
    have h := h10 y
    have hmul : ENNReal.ofReal p * ν₁ y ≤ ν₀ y := by
      calc ENNReal.ofReal p * ν₁ y
          ≤ ENNReal.ofReal p * (ENNReal.ofReal (Real.exp ε₀) * ν₀ y) :=
            mul_le_mul_of_nonneg_left h zero_le
        _ = (ENNReal.ofReal p * ENNReal.ofReal (Real.exp ε₀)) * ν₀ y := by ring
        _ = ν₀ y := by
            rw [← ENNReal.ofReal_mul hp_pos.le, hpE, ENNReal.ofReal_one, one_mul]
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top ν₁ y),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top ν₀ y),
      ← ENNReal.ofReal_mul hp_pos.le] at hmul
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hmul
  have h10_real : ∀ y, p * (ν₀ y).toReal ≤ (ν₁ y).toReal := fun y => by
    have h := h01 y
    have hmul : ENNReal.ofReal p * ν₀ y ≤ ν₁ y := by
      calc ENNReal.ofReal p * ν₀ y
          ≤ ENNReal.ofReal p * (ENNReal.ofReal (Real.exp ε₀) * ν₁ y) :=
            mul_le_mul_of_nonneg_left h zero_le
        _ = (ENNReal.ofReal p * ENNReal.ofReal (Real.exp ε₀)) * ν₁ y := by ring
        _ = ν₁ y := by
            rw [← ENNReal.ofReal_mul hp_pos.le, hpE, ENNReal.ofReal_one, one_mul]
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top ν₀ y),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top ν₁ y),
      ← ENNReal.ofReal_mul hp_pos.le] at hmul
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hmul
  have hrest_real : ∀ i y, (p / 2) * ((ν₀ y).toReal + (ν₁ y).toReal) ≤ (ν_rest i y).toReal := by
    intro i y
    have h := hrest i y
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top ν₀ y),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top ν₁ y),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top (ν_rest i) y),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h
  let η₀ : PMF Y := mkRealPMF
    (fun y => ((ν₀ y).toReal - p * (ν₁ y).toReal) / (1 - p))
    (fun y => div_nonneg (by linarith [h01_real y]) h1mp_pos.le)
    (by
      have h := ((htoReal_sum ν₀).sub ((htoReal_sum ν₁).mul_left p)).div_const (1 - p)
      have hval : (1 - p * 1) / (1 - p) = 1 := by rw [mul_one, div_self h1mp_pos.ne']
      rwa [hval] at h)
  let η₁ : PMF Y := mkRealPMF
    (fun y => ((ν₁ y).toReal - p * (ν₀ y).toReal) / (1 - p))
    (fun y => div_nonneg (by linarith [h10_real y]) h1mp_pos.le)
    (by
      have h := ((htoReal_sum ν₁).sub ((htoReal_sum ν₀).mul_left p)).div_const (1 - p)
      have hval : (1 - p * 1) / (1 - p) = 1 := by rw [mul_one, div_self h1mp_pos.ne']
      rwa [hval] at h)
  let lam : Fin m → PMF Y := fun i => mkRealPMF
    (fun y => ((ν_rest i y).toReal - (p / 2) * ((ν₀ y).toReal + (ν₁ y).toReal)) / (1 - p))
    (fun y => div_nonneg (by linarith [hrest_real i y]) h1mp_pos.le)
    (by
      have h := ((htoReal_sum (ν_rest i)).sub
        (((htoReal_sum ν₀).add (htoReal_sum ν₁)).mul_left (p / 2))).div_const (1 - p)
      have hval : (1 - p / 2 * (1 + 1)) / (1 - p) = 1 := by
        have : p / 2 * (1 + 1) = p := by ring
        rw [this, div_self h1mp_pos.ne']
      rwa [hval] at h)
  -- Exact convex-mixture identities for `ν₀`, `ν₁`, and `ν_rest i`
  set p₁ : ℝ := Real.exp ε₀ / (Real.exp ε₀ + 1)
  set p₂ : ℝ := 1 - p₁
  have hp1_half : 1 / 2 ≤ p₁ := by
    dsimp only [p₁]; rw [le_div_iff₀ hEp1_pos]; linarith [Real.one_le_exp hε₀.le]
  have hp1_le : p₁ ≤ 1 := by
    dsimp only [p₁]; rw [div_le_one hEp1_pos]; linarith
  have hp2_eq : p₂ = 1 / (Real.exp ε₀ + 1) := by
    dsimp only [p₂, p₁]; field_simp [hEp1_pos.ne']; ring
  have hν₀_mix : ν₀ = mixPMF p₁ (by linarith) hp1_le η₀ η₁ := by
    ext y
    rw [mixPMF_apply, ← ENNReal.ofReal_toReal (PMF.apply_ne_top ν₀ y)]
    dsimp only [η₀, η₁]
    rw [mkRealPMF_apply, mkRealPMF_apply]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add
        (mul_nonneg (by linarith) (div_nonneg (by linarith [h01_real y]) h1mp_pos.le))
        (mul_nonneg (by linarith) (div_nonneg (by linarith [h10_real y]) h1mp_pos.le))]
    congr 1
    have h1p1 : 1 - p₁ = p₂ := rfl
    rw [h1p1, hp2_eq]
    dsimp only [p₁]
    have h1mp_E : 1 - p = (Real.exp ε₀ - 1) / Real.exp ε₀ := by
      dsimp only [p]; rw [Real.exp_neg]; field_simp [hE_pos.ne']
    have hEm1_ne : Real.exp ε₀ - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hε₀]
    rw [h1mp_E]
    have hp_inv : p = (Real.exp ε₀)⁻¹ := Real.exp_neg ε₀
    rw [hp_inv]
    field_simp [hE_pos.ne', hEp1_pos.ne', hEm1_ne]
    ring
  have hν₁_mix : ν₁ = mixPMF p₂ (by linarith) (by linarith) η₀ η₁ := by
    ext y
    rw [mixPMF_apply, ← ENNReal.ofReal_toReal (PMF.apply_ne_top ν₁ y)]
    dsimp only [η₀, η₁]
    rw [mkRealPMF_apply, mkRealPMF_apply]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add
        (mul_nonneg (by linarith) (div_nonneg (by linarith [h01_real y]) h1mp_pos.le))
        (mul_nonneg (by linarith) (div_nonneg (by linarith [h10_real y]) h1mp_pos.le))]
    congr 1
    have h1p2 : 1 - p₂ = p₁ := by dsimp only [p₂]; ring
    rw [h1p2, hp2_eq]
    dsimp only [p₁]
    have h1mp_E : 1 - p = (Real.exp ε₀ - 1) / Real.exp ε₀ := by
      dsimp only [p]; rw [Real.exp_neg]; field_simp [hE_pos.ne']
    have hEm1_ne : Real.exp ε₀ - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hε₀]
    rw [h1mp_E]
    have hp_inv : p = (Real.exp ε₀)⁻¹ := Real.exp_neg ε₀
    rw [hp_inv]
    field_simp [hE_pos.ne', hEp1_pos.ne', hEm1_ne]
    ring
  have hν_rest_bind : ∀ i : Fin m,
      ν_rest i = (coinPMF p hp_pos.le hp_lt1.le).bind fun isClone =>
        (coinPMF (1 / 2) (by norm_num) (by norm_num)).bind fun coin =>
          if isClone then (if coin then η₀ else η₁) else lam i := by
    intro i
    ext y
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, coinPMF_true, coinPMF_false,
      ↓reduceIte, Bool.false_eq_true]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, ← mul_add, ← add_mul,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (ν_rest i) y)]
    dsimp only [η₀, η₁, lam]
    rw [mkRealPMF_apply, mkRealPMF_apply, mkRealPMF_apply]
    rw [← ENNReal.ofReal_add (div_nonneg (by linarith [h01_real y]) h1mp_pos.le)
        (div_nonneg (by linarith [h10_real y]) h1mp_pos.le),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hp_pos.le,
      ← ENNReal.ofReal_mul h1mp_pos.le,
      ← ENNReal.ofReal_add
        (mul_nonneg hp_pos.le (mul_nonneg (by norm_num)
          (add_nonneg (div_nonneg (by linarith [h01_real y]) h1mp_pos.le)
            (div_nonneg (by linarith [h10_real y]) h1mp_pos.le))))
        (mul_nonneg h1mp_pos.le (div_nonneg (by linarith [hrest_real i y]) h1mp_pos.le))]
    congr 1
    field_simp [h1mp_pos.ne']
    ring
  -- Factor `shufflePMF (indepTuple (Fin.cons η_b ν_rest))` through `P_b.bind K`
  let cloneMask : PMF (Fin m → Bool) :=
    Cslib.Probability.PMF.pi (fun _ : Fin m => coinPMF p hp_pos.le hp_lt1.le)
  let K : (Fin m → Bool) × ℕ → PMF (Fin (m + 1) → Y) :=
    fun p => shufflePMF (indepTuple (slotDist η₀ η₁ lam p.1 p.2))
  let P₀ : PMF ((Fin m → Bool) × ℕ) :=
    cloneMask.bind fun s => ((binomHalf (boolCount s)).map (· + 1)).map (s, ·)
  let P₁ : PMF ((Fin m → Bool) × ℕ) :=
    cloneMask.bind fun s => (binomHalf (boolCount s)).map (s, ·)
  have hfactor : ∀ b₀ : Bool,
      shufflePMF (indepTuple (Fin.cons (if b₀ then η₀ else η₁) ν_rest)) =
      (cloneMask.bind fun s =>
        ((binomHalf (boolCount s)).map fun a => (s, (if b₀ then 1 else 0) + a))).bind K := by
    intro b₀
    have hrest_eq : ν_rest = fun i => (coinPMF p hp_pos.le hp_lt1.le).bind fun isClone =>
        (coinPMF (1 / 2) (by norm_num) (by norm_num)).bind fun coin =>
          if isClone then (if coin then η₀ else η₁) else lam i := funext hν_rest_bind
    rw [hrest_eq, indepTuple_cons, indepTuple_bind_bool]
    have hpull_s :
        ((if b₀ then η₀ else η₁).bind fun y₀ =>
          (cloneMask.bind fun s => indepTuple fun i =>
            (coinPMF (1 / 2) (by norm_num) (by norm_num)).bind fun coin =>
              if s i then (if coin then η₀ else η₁) else lam i).map (Fin.cons y₀)) =
        cloneMask.bind fun s => (fairCoins m).bind fun w =>
          indepTuple (Fin.cons (if b₀ then η₀ else η₁)
            (fun i => if s i then (if w i then η₀ else η₁) else lam i)) := by
      simp_rw [PMF.map_bind, indepTuple_bind_bool, PMF.map_bind]
      rw [PMF.bind_comm]
      congr 1; funext s
      rw [PMF.bind_comm]
      congr 1; funext w
      rw [indepTuple_cons]
    rw [hpull_s, shufflePMF_bind, PMF.bind_bind]
    congr 1; funext s
    rw [shufflePMF_bind]
    have hstep_w : ∀ w : Fin m → Bool,
        shufflePMF (indepTuple (Fin.cons (if b₀ then η₀ else η₁)
          (fun i => if s i then (if w i then η₀ else η₁) else lam i))) =
        K (s, (if b₀ then 1 else 0) +
          (Finset.univ.filter fun i : Fin m => s i = true ∧ w i = true).card) := by
      intro w
      obtain ⟨τ, hτ⟩ := exists_perm_slotDist η₀ η₁ lam s b₀ w
      dsimp only [K]
      have hcons_cases :
          Fin.cons (if b₀ then η₀ else η₁)
            (fun i => if s i then (if w i then η₀ else η₁) else lam i) =
          Fin.cases (motive := fun _ => PMF Y) (if b₀ then η₀ else η₁)
            (fun i => if s i then (if w i then η₀ else η₁) else lam i) := by
        funext i
        refine Fin.cases (by simp) (fun _ => by simp) i
      rw [hcons_cases, ← hτ, shufflePMF_indepTuple_comp_perm]
    simp_rw [hstep_w]
    rw [← fairCoins_map_filter_count s, PMF.map_comp, PMF.bind_map]
    rfl
  have hP0_eq : shufflePMF (indepTuple (Fin.cons η₀ ν_rest)) = P₀.bind K := by
    have h := hfactor true
    simpa [P₀, PMF.map_comp, Function.comp_def, add_comm] using h
  have hP1_eq : shufflePMF (indepTuple (Fin.cons η₁ ν_rest)) = P₁.bind K := by
    have h := hfactor false
    simpa [P₁] using h
  have hmix0 :
      shufflePMF (indepTuple (Fin.cons ν₀ ν_rest)) =
      (mixPMF p₁ (by linarith) hp1_le P₀ P₁).bind K := by
    rw [hν₀_mix, mixPMF_eq_coinPMF_bind, shufflePMF_indepTuple_cons_bind,
      mixPMF_eq_coinPMF_bind, PMF.bind_bind]
    congr 1; funext b
    cases b <;> simp [hP0_eq, hP1_eq]
  have hmix1 :
      shufflePMF (indepTuple (Fin.cons ν₁ ν_rest)) =
      (mixPMF p₂ (by linarith) (by linarith) P₀ P₁).bind K := by
    rw [hν₁_mix, mixPMF_eq_coinPMF_bind, shufflePMF_indepTuple_cons_bind,
      mixPMF_eq_coinPMF_bind, PMF.bind_bind]
    congr 1; funext b
    cases b <;> simp [hP0_eq, hP1_eq]
  -- Apply data processing and exact mixture contraction (`hockeyStick_mixPMF_le`)
  set τ : ℝ := 8 * Real.sqrt (Real.exp ε₀ * Real.log (4 / δ)) / Real.sqrt ((m + 1 : ℕ) : ℝ) +
    8 * Real.exp ε₀ / ((m + 1 : ℕ) : ℝ)
  have hτ_nn : 0 ≤ τ := by
    dsimp only [τ]
    have h4δ : 1 ≤ 4 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hL4_nn : 0 ≤ Real.log (4 / δ) := Real.log_nonneg h4δ
    positivity
  have hp_diff_eq : p₁ - p₂ = (Real.exp ε₀ - 1) / (Real.exp ε₀ + 1) := by
    rw [hp2_eq]; dsimp only [p₁]; field_simp [hEp1_pos.ne']
  have hexp_amp : Real.exp (amplifiedEps (m + 1) ε₀ δ) = 1 + (p₁ - p₂) * τ := by
    unfold amplifiedEps
    rw [← hp_diff_eq]
    have harg_pos : 0 < 1 + (p₁ - p₂) * τ := by
      have : 0 ≤ p₁ - p₂ := by dsimp only [p₂]; linarith
      nlinarith
    exact Real.exp_log harg_pos
  rw [hexp_amp, hmix0, hmix1]
  refine (hockeyStick_bind_le _ _ _ K).trans ?_
  refine (hockeyStick_mixPMF_le hp1_half hp1_le hτ_nn P₀ P₁).trans ?_
  -- Bound `hockeyStick (1 + τ) P₀ P₁` via Chernoff on `cloneMask` + Hoeffding on `binomHalf`
  obtain ⟨_, hchernoff, hhoeff_cond⟩ :=
    clones_analytic_bounds (Nat.succ_pos m) hε₀.le hδ0 hδ1 hcond
  have hbind_le :
      hockeyStick (ENNReal.ofReal (1 + τ)) P₀ P₁ ≤
      ∑' s : Fin m → Bool, cloneMask s *
        hockeyStick (ENNReal.ofReal (1 + τ))
          ((binomHalf (boolCount s)).map (· + 1)) (binomHalf (boolCount s)) := by
    refine (hockeyStick_bind_right_le _ cloneMask _ _).trans ?_
    refine tsum_le_tsum fun s => ?_
    exact mul_le_mul_of_nonneg_left (hockeyStick_map_le _ _ _ (s, ·)) zero_le
  refine hbind_le.trans ?_
  set μ : ℝ := ((m : ℕ) : ℝ) * p
  have hμ_eq : μ = (((m + 1) - 1 : ℕ) : ℝ) * p := by simp [μ]
  rw [tsum_fintype]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s => (boolCount s : ℝ) ≤ (1 - 2 / 5 : ℝ) * μ)]
  have hbad_le :
      ∑ s ∈ Finset.univ.filter (fun s => (boolCount s : ℝ) ≤ (1 - 2 / 5 : ℝ) * μ),
        cloneMask s * hockeyStick (ENNReal.ofReal (1 + τ))
          ((binomHalf (boolCount s)).map (· + 1)) (binomHalf (boolCount s)) ≤
      ENNReal.ofReal (δ / 2) := by
    calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s => (boolCount s : ℝ) ≤ (1 - 2 / 5 : ℝ) * μ),
            cloneMask s :=
          Finset.sum_le_sum fun s _ => mul_le_of_le_one_right zero_le (hockeyStick_le_one _ _ _)
      _ = cloneMask.toOuterMeasure
            {s : Fin m → Bool |
              ∑ i : Fin m, (if s i then (1 : ℝ) else 0) ≤ (1 - 2 / 5 : ℝ) * μ} := by
          rw [PMF.toOuterMeasure_apply, tsum_fintype]
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hcard :
              (boolCount s : ℝ) = ∑ i : Fin m, if s i then (1 : ℝ) else 0 := by
            simp [boolCount, Finset.sum_boole]
          rw [hcard]
      _ ≤ ENNReal.ofReal (Real.exp (-((2 / 5 : ℝ) ^ 2 * μ / 2))) := by
          let score : Fin m → Bool → ℝ := fun _ b => if b then (1 : ℝ) else 0
          have hmean :
              μ ≤ ∑ i : Fin m, ∑ a : Bool,
                (coinPMF p hp_pos.le hp_lt1.le a).toReal * score i a := by
            have hcoord (i : Fin m) :
                (∑ a : Bool, (coinPMF p hp_pos.le hp_lt1.le a).toReal * score i a) = p := by
              rw [Fintype.sum_bool]
              simp [score, coinPMF_true, coinPMF_false, ENNReal.toReal_ofReal hp_pos.le]
            simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              μ]
            exact le_rfl
          have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
            (p := fun _ : Fin m => coinPMF p hp_pos.le hp_lt1.le)
            score (fun _ a _ => by cases a <;> simp [score]) hmean (by norm_num : (0 : ℝ) ≤ 2 / 5)
          have hne_top :
              cloneMask.toOuterMeasure
                {s : Fin m → Bool | ∑ i : Fin m, (if s i then (1 : ℝ) else 0) ≤
                  (1 - 2 / 5 : ℝ) * μ} ≠ ⊤ :=
            toOuterMeasure_ne_top _ _
          rw [← ENNReal.ofReal_toReal hne_top]
          exact ENNReal.ofReal_le_ofReal hch
      _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal (hμ_eq ▸ hchernoff)
  have hgood_le :
      ∑ s ∈ Finset.univ.filter (fun s => ¬ (boolCount s : ℝ) ≤ (1 - 2 / 5 : ℝ) * μ),
        cloneMask s * hockeyStick (ENNReal.ofReal (1 + τ))
          ((binomHalf (boolCount s)).map (· + 1)) (binomHalf (boolCount s)) ≤
      ENNReal.ofReal (δ / 2) := by
    calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s => ¬ (boolCount s : ℝ) ≤ (1 - 2 / 5 : ℝ) * μ),
            cloneMask s * ENNReal.ofReal (δ / 2) := by
          refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ zero_le
          have hgt : (1 - 2 / 5 : ℝ) * (((m + 1) - 1 : ℕ) : ℝ) * p < (boolCount s : ℝ) := by
            have := not_le.mp (Finset.mem_filter.mp hs).2
            simpa [μ, mul_assoc] using this
          obtain ⟨ht0, htc, hexp_le⟩ := hhoeff_cond (boolCount s) (by simpa [mul_assoc] using hgt)
          exact (hockeyStick_binomHalf_succ_le (boolCount s) hτ_nn ht0 htc).trans
            (ENNReal.ofReal_le_ofReal hexp_le)
      _ ≤ ∑ s : Fin m → Bool, cloneMask s * ENNReal.ofReal (δ / 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
      _ = ENNReal.ofReal (δ / 2) := by
          have hsum1 : ∑ s : Fin m → Bool, cloneMask s = 1 := by
            simpa [tsum_fintype] using cloneMask.tsum_coe
          rw [← Finset.sum_mul, hsum1, one_mul]
  calc _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hbad_le hgood_le
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end BinomialClones

/-! ### Main Theorem 2 (`th:DP_amp_gen`, Section 5, `main.tex:494–497`) -/

/-- **Theorem 2 (`th:DP_amp_gen`) — Privacy Amplification by Shuffling**
(Section 5, `main.tex:494–497`; Appendix C, `main.tex:890–892`, proving Theorem 3.8 of
Feldman–McMillan–Talwar [FOCS 2021 / SIAM J. Comput. 2022] unconditionally under standard Lean
axioms):

If the local randomizer `R : X → PMF Y` satisfies `(ε₀, δ₀)`-local differential privacy
(`ε₀ ≥ 0`, `δ₀ ≥ 0`), then for every `n ≥ 1` and `δ ∈ (0, 1]` satisfying
`ε₀ ≤ ln (n / (16 ln (2 / δ)))`, the shuffled mechanism `shuffleMechanism n R` satisfies
`(ε, δ + (e^ε + 1)(e^{-ε₀}/2 + 1) n δ₀)`-differential privacy with respect to
`Cslib.Privacy.HammingAdjacent`, where `ε = amplifiedEps n ε₀ δ`. -/
theorem shuffle_dp_amplification {X : Type*} {Y : Type*} {n : ℕ} (hn : 0 < n)
    {R : X → PMF Y} {ε₀ δ₀ δ : ℝ} (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hLDP : DifferentiallyPrivate (fun _ _ : X => True) R ε₀ (ENNReal.ofReal δ₀))
    (hcond : ε₀ ≤ Real.log ((n : ℝ) / (16 * Real.log (2 / δ)))) :
    DifferentiallyPrivate HammingAdjacent (shuffleMechanism n R)
      (amplifiedEps n ε₀ δ) (ENNReal.ofReal (amplifiedDelta n ε₀ δ₀ δ)) := by
  classical
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x x' hadj
  -- Handle `x = x'` immediately
  by_cases hxx' : x = x'
  · subst hxx'
    have hε_nn : 0 ≤ amplifiedEps n ε₀ δ := by
      unfold amplifiedEps
      refine Real.log_nonneg ?_
      have h4δ : 1 ≤ 4 / δ := by rw [le_div_iff₀ hδ0]; linarith
      have hL4 : 0 ≤ Real.log (4 / δ) := Real.log_nonneg h4δ
      have hnum : 0 ≤ Real.exp ε₀ - 1 := by linarith [Real.one_le_exp hε₀]
      have hden : 0 < Real.exp ε₀ + 1 := by positivity
      have hterm : 0 ≤ ((Real.exp ε₀ - 1) / (Real.exp ε₀ + 1)) *
          (8 * Real.sqrt (Real.exp ε₀ * Real.log (4 / δ)) / Real.sqrt (n : ℝ) +
            8 * Real.exp ε₀ / (n : ℝ)) := by positivity
      linarith
    rw [hockeyStick_self (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε_nn))]
    exact zero_le
  -- Find the unique differing index `i₀ : Fin n`, and permute it to `0`
  have hex : ∃ i₀ : Fin n, x i₀ ≠ x' i₀ := by
    by_contra hall
    push Not at hall
    exact hxx' (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hupd : x' = Function.update x i₀ (x' i₀) := hadj.eq_update hi₀
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ m =>
    let swap0 : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
    let xP : Fin (m + 1) → X := x ∘ swap0
    let xP' : Fin (m + 1) → X := x' ∘ swap0
    have hshuf_x : shuffleMechanism (m + 1) R x = shufflePMF (indepTuple (fun i => R (xP i))) :=
      shuffleMechanism_eq_shufflePMF_comp_perm R x swap0
    have hshuf_x' :
        shuffleMechanism (m + 1) R x' = shufflePMF (indepTuple (fun i => R (xP' i))) :=
      shuffleMechanism_eq_shufflePMF_comp_perm R x' swap0
    have hrest_eq : ∀ i : Fin m, xP' i.succ = xP i.succ := by
      intro i
      dsimp only [xP, xP']
      rw [hupd]
      have hne : swap0 i.succ ≠ i₀ := by
        intro h
        have := swap0.injective (h.trans (Equiv.swap_apply_left 0 i₀).symm)
        exact Fin.succ_ne_zero i this
      exact Function.update_of_ne hne _ x
    let μ₀ : PMF Y := R (xP 0)
    let μ₁ : PMF Y := R (xP' 0)
    let μ_rest : Fin m → PMF Y := fun i => R (xP i.succ)
    have hcons_x : (fun i => R (xP i)) = Fin.cons μ₀ μ_rest := by
      funext i; refine Fin.cases rfl (fun j => rfl) i
    have hcons_x' : (fun i => R (xP' i)) = Fin.cons μ₁ μ_rest := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      simp [μ_rest, hrest_eq j]
    rw [hshuf_x, hshuf_x', hcons_x, hcons_x']
    -- Apply Coupling Lemmas A and B to approximate `(μ₀, μ₁, μ_rest)` by `(ν₀, ν₁, ν_rest)`
    have hLDP_hs := DifferentiallyPrivate.iff_hockeyStick_le.mp hLDP
    obtain ⟨ν₀, ν₁, hν01, hν10, hmid, htv0, htv1⟩ :=
      exists_pure_pair_of_hockeyStick_le hε₀ hδ₀ μ₀ μ₁ (hLDP_hs trivial) (hLDP_hs trivial)
    have hrest_ex : ∀ i : Fin m, ∃ ν : PMF Y,
        (∀ y, ENNReal.ofReal (Real.exp (-ε₀) / 2) * (ν₀ y + ν₁ y) ≤ ν y) ∧
        hockeyStick 1 (μ_rest i) ν ≤ ENNReal.ofReal (Real.exp (-ε₀) * δ₀) := by
      intro i
      obtain ⟨ν, hlb, htv⟩ :=
        exists_lower_bounded_of_hockeyStick_le hε₀ hδ₀ μ₀ μ₁ (μ_rest i)
          (hLDP_hs trivial) (hLDP_hs trivial)
      exact ⟨ν, fun y => (hmid y).symm ▸ hlb y, htv⟩
    choose ν_rest hν_lb hν_tv using hrest_ex
    -- Total variation bounds between true and coupled shuffled products
    let tvBound : ℝ := (Real.exp (-ε₀) / 2 + 1) * ((m + 1 : ℕ) : ℝ) * δ₀
    have htv_sum_le :
        ENNReal.ofReal (δ₀ / (Real.exp ε₀ + 1)) +
          ∑ _i : Fin m, ENNReal.ofReal (Real.exp (-ε₀) * δ₀) ≤
        ENNReal.ofReal tvBound := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
        ← ENNReal.ofReal_add (div_nonneg hδ₀ (by positivity)) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hE1 : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
      have hdiv_le : δ₀ / (Real.exp ε₀ + 1) ≤ δ₀ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hexp_le1 : Real.exp (-ε₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hterm_m : (m : ℝ) * (Real.exp (-ε₀) * δ₀) ≤ (m : ℝ) * δ₀ := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hδ₀]
      have hmp1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      dsimp only [tvBound]
      rw [hmp1]
      nlinarith [Real.exp_pos (-ε₀), Nat.cast_nonneg (α := ℝ) m]
    have htv_P :
        hockeyStick 1
          (shufflePMF (indepTuple (Fin.cons μ₀ μ_rest)))
          (shufflePMF (indepTuple (Fin.cons ν₀ ν_rest))) ≤
        ENNReal.ofReal tvBound := by
      refine (hockeyStick_shufflePMF_le 1 _ _).trans ?_
      refine (hockeyStick_one_indepTuple_le _ _).trans ?_
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact (add_le_add htv0 (Finset.sum_le_sum fun i _ => hν_tv i)).trans htv_sum_le
    have htv_Q :
        hockeyStick 1
          (shufflePMF (indepTuple (Fin.cons ν₁ ν_rest)))
          (shufflePMF (indepTuple (Fin.cons μ₁ μ_rest))) ≤
        ENNReal.ofReal tvBound := by
      rw [hockeyStick_one_comm]
      refine (hockeyStick_shufflePMF_le 1 _ _).trans ?_
      refine (hockeyStick_one_indepTuple_le _ _).trans ?_
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact (add_le_add htv1 (Finset.sum_le_sum fun i _ => hν_tv i)).trans htv_sum_le
    -- Pure-clones hockey-stick bound on `(ν₀, ν₁, ν_rest)`
    set Eε : ℝ := Real.exp (amplifiedEps (m + 1) ε₀ δ)
    have hpure :
        hockeyStick (ENNReal.ofReal Eε)
          (shufflePMF (indepTuple (Fin.cons ν₀ ν_rest)))
          (shufflePMF (indepTuple (Fin.cons ν₁ ν_rest))) ≤
        ENNReal.ofReal δ := by
      rcases eq_or_lt_of_le hε₀ with rfl | hε₀_pos
      · -- At `ε₀ = 0`, `ν₀ = ν₁` pointwise, so the two coupled distributions are identical!
        have hνeq : ν₀ = ν₁ := by
          ext y
          have h1 := hν01 y
          have h2 := hν10 y
          simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1 h2
          exact le_antisymm h1 h2
        rw [hνeq]
        have hEε1 : 1 ≤ ENNReal.ofReal Eε := by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [Eε, amplifiedEps]
          simp
        rw [hockeyStick_self hEε1]
        exact zero_le
      · exact hockeyStick_shuffle_pure_clones_le hε₀_pos hδ0 hδ1 hcond ν₀ ν₁ ν_rest
          hν01 hν10 hν_lb
    -- Two applications of `hockeyStick_mul_le` assemble the approximate-LDP triangle inequality
    have htri1 := hockeyStick_mul_le 1 (ENNReal.ofReal Eε)
      (shufflePMF (indepTuple (Fin.cons μ₀ μ_rest)))
      (shufflePMF (indepTuple (Fin.cons ν₀ ν_rest)))
      (shufflePMF (indepTuple (Fin.cons ν₁ ν_rest)))
    rw [one_mul, one_mul] at htri1
    have htri2 := hockeyStick_mul_le (ENNReal.ofReal Eε) 1
      (shufflePMF (indepTuple (Fin.cons μ₀ μ_rest)))
      (shufflePMF (indepTuple (Fin.cons ν₁ ν_rest)))
      (shufflePMF (indepTuple (Fin.cons μ₁ μ_rest)))
    rw [mul_one] at htri2
    have hcombined :
        hockeyStick (ENNReal.ofReal Eε)
          (shufflePMF (indepTuple (Fin.cons μ₀ μ_rest)))
          (shufflePMF (indepTuple (Fin.cons μ₁ μ_rest))) ≤
        ENNReal.ofReal tvBound + ENNReal.ofReal δ + ENNReal.ofReal Eε * ENNReal.ofReal tvBound := by
      calc _ ≤ hockeyStick (ENNReal.ofReal Eε)
              (shufflePMF (indepTuple (Fin.cons μ₀ μ_rest)))
              (shufflePMF (indepTuple (Fin.cons ν₁ ν_rest))) +
            ENNReal.ofReal Eε * hockeyStick 1
              (shufflePMF (indepTuple (Fin.cons ν₁ ν_rest)))
              (shufflePMF (indepTuple (Fin.cons μ₁ μ_rest))) := htri2
        _ ≤ (ENNReal.ofReal tvBound + ENNReal.ofReal δ) +
            ENNReal.ofReal Eε * ENNReal.ofReal tvBound := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left htv_Q zero_le)
          exact htri1.trans (add_le_add htv_P hpure)
    refine hcombined.trans ?_
    have htvB_nn : 0 ≤ tvBound := by dsimp only [tvBound]; positivity
    have hEε_nn : 0 ≤ Eε := (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul hEε_nn, ← ENNReal.ofReal_add htvB_nn hδ0.le,
      ← ENNReal.ofReal_add (add_nonneg htvB_nn hδ0.le) (mul_nonneg hEε_nn htvB_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [amplifiedDelta, tvBound, Eε]
    linarith

/-- Existential form matching the literal phrasing of Theorem 2 (`th:DP_amp_gen`, Section 5,
`main.tex:494–497`): there exists `ε ≤ ln (1 + …)` such that `shuffleMechanism n R` satisfies
`(ε, δ + (e^ε + 1)(e^{-ε₀}/2 + 1) n δ₀)`-DP. -/
theorem shuffle_dp_amplification_exists {X : Type*} {Y : Type*} {n : ℕ} (hn : 0 < n)
    {R : X → PMF Y} {ε₀ δ₀ δ : ℝ} (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hLDP : DifferentiallyPrivate (fun _ _ : X => True) R ε₀ (ENNReal.ofReal δ₀))
    (hcond : ε₀ ≤ Real.log ((n : ℝ) / (16 * Real.log (2 / δ)))) :
    ∃ ε : ℝ,
      ε ≤ Real.log (1 + ((Real.exp ε₀ - 1) / (Real.exp ε₀ + 1)) *
        (8 * Real.sqrt (Real.exp ε₀ * Real.log (4 / δ)) / Real.sqrt (n : ℝ) +
          8 * Real.exp ε₀ / (n : ℝ))) ∧
      DifferentiallyPrivate HammingAdjacent (shuffleMechanism n R)
        ε (ENNReal.ofReal (δ + (Real.exp ε + 1) * (Real.exp (-ε₀) / 2 + 1) * (n : ℝ) * δ₀)) :=
  ⟨amplifiedEps n ε₀ δ, le_rfl,
    shuffle_dp_amplification hn hε₀ hδ₀ hδ0 hδ1 hLDP hcond⟩

/-! ### Joint non-vacuity witness for Theorem 2 (`th:DP_amp_gen`) -/

/-- Binary randomized response at privacy level `ε₀`: preserves the input bit with
probability `e^{ε₀} / (e^{ε₀} + 1)` and flips it with probability `1 / (e^{ε₀} + 1)`. -/
noncomputable def binaryRandomizedResponse (ε₀ : ℝ) (x : Bool) : PMF Bool :=
  mixPMF (Real.exp ε₀ / (Real.exp ε₀ + 1))
    (div_nonneg (Real.exp_pos ε₀).le (by positivity))
    ((div_le_one (by positivity)).mpr (by linarith))
    (PMF.pure x) (PMF.pure (!x))

/-- **Joint non-vacuity witness for Theorem 2 (`th:DP_amp_gen`)**:
for `n = 1000`, `ε₀ = 1`, `δ₀ = 0`, `δ = 1 / 2`, the non-degenerate binary randomized response
mechanism `R = binaryRandomizedResponse 1` satisfies `(1, 0)`-local DP, satisfies the
threshold condition `1 ≤ ln (1000 / (16 ln 4))`, yields a genuine `(amplifiedEps, 1/2)`-DP
shuffled mechanism, and achieves strict privacy amplification (`amplifiedEps 1000 1 (1/2) < 1`). -/
theorem shuffle_dp_amplification_nonvacuous :
    let R := binaryRandomizedResponse 1
    DifferentiallyPrivate (fun _ _ : Bool => True) R 1 (ENNReal.ofReal 0) ∧
    (1 : ℝ) ≤ Real.log ((1000 : ℝ) / (16 * Real.log (2 / (1 / 2 : ℝ)))) ∧
    DifferentiallyPrivate HammingAdjacent (shuffleMechanism 1000 R)
      (amplifiedEps 1000 1 (1 / 2)) (ENNReal.ofReal (amplifiedDelta 1000 1 0 (1 / 2))) ∧
    amplifiedEps 1000 1 (1 / 2) < 1 := by
  intro R
  have hE1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hE2 : Real.exp 1 < (2.719 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) = 2 * Real.log 2 := by
    have : (2 / (1 / 2 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have hlog8 : Real.log (4 / (1 / 2 : ℝ)) = 3 * Real.log 2 := by
    have : (4 / (1 / 2 : ℝ)) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have hLDP : DifferentiallyPrivate (fun _ _ : Bool => True) R 1 (ENNReal.ofReal 0) := by
    rw [ENNReal.ofReal_zero, DifferentiallyPrivate.iff_apply_le]
    intro x y _ b
    have hEp1 : 0 < Real.exp 1 + 1 := by positivity
    have h1sub : 1 - Real.exp 1 / (Real.exp 1 + 1) = 1 / (Real.exp 1 + 1) := by
      field_simp [hEp1.ne']; ring
    dsimp only [R, binaryRandomizedResponse]
    rw [mixPMF_apply, mixPMF_apply, h1sub]
    cases x <;> cases y <;> cases b <;>
      simp only [PMF.pure_apply, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero, add_zero, zero_add]
    all_goals
      try exact le_mul_of_one_le_left zero_le (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp zero_le_one))
    all_goals
      rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le]
      refine ENNReal.ofReal_le_ofReal ?_
      field_simp [hEp1.ne']
      nlinarith
  have hcond : (1 : ℝ) ≤ Real.log ((1000 : ℝ) / (16 * Real.log (2 / (1 / 2 : ℝ)))) := by
    rw [hlog4]
    have hden_pos : 0 < 16 * (2 * Real.log 2) := by
      have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    rw [← Real.exp_le_exp, Real.exp_log (div_pos (by norm_num) hden_pos), le_div_iff₀ hden_pos]
    nlinarith
  have hdp := shuffle_dp_amplification (n := 1000) (by norm_num) zero_le_one le_rfl
    (by norm_num) (by norm_num) hLDP hcond
  have hamp : amplifiedEps 1000 1 (1 / 2) < 1 := by
    unfold amplifiedEps
    rw [hlog8]
    push_cast
    have hEm1 : 0 ≤ Real.exp 1 - 1 := by linarith
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have harg_pos : 0 < 1 + ((Real.exp 1 - 1) / (Real.exp 1 + 1)) *
        (8 * Real.sqrt (Real.exp 1 * (3 * Real.log 2)) / Real.sqrt (1000 : ℝ) +
          8 * Real.exp 1 / (1000 : ℝ)) := by
      positivity
    rw [Real.log_lt_iff_lt_exp harg_pos]
    have hsqrt_num : Real.sqrt (Real.exp 1 * (3 * Real.log 2)) < 2.5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith
    have hsqrt_den : (30 : ℝ) < Real.sqrt (1000 : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hfrac1 : 8 * Real.sqrt (Real.exp 1 * (3 * Real.log 2)) / Real.sqrt (1000 : ℝ) < 2 / 3 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hratio : (Real.exp 1 - 1) / (Real.exp 1 + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hfrac2 : 8 * Real.exp 1 / (1000 : ℝ) < 0.03 := by linarith
    have hbr_nn : 0 ≤ 8 * Real.sqrt (Real.exp 1 * (3 * Real.log 2)) / Real.sqrt (1000 : ℝ) +
        8 * Real.exp 1 / (1000 : ℝ) := by positivity
    nlinarith
  exact ⟨hLDP, hcond, hdp, hamp⟩

end Papers.arxiv_2509_01253
