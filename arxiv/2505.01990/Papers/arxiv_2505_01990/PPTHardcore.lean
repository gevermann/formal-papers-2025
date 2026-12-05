module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.PPTSGD
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Round Rejection Sampling and Hardcore Moment-Matching Sampler

Completes the uniform strict PPT hardcore moment-matching sampler (`thm:general-2`,
`thm:intro-moment-match`, `t1.tex`, `intro.tex:131-137`) by combining `pptRunSGD` from
`PPTSGD` with `K_rej`-round rejection sampling and fresh fallback.

## Main definitions

* `Papers.arxiv_2505_01990.geoSum`, `rejectFallbackPMF`: exact law of bounded-round rejection
  sampling with fresh fallback.
* `Papers.arxiv_2505_01990.pptRejectWithSupport`, `pptHardcoreWithSupport`,
  `pptHardcoreSampler`: uniform strict PPT hardcore moment-matching samplers.
* `Papers.arxiv_2505_01990.plantedCliqueWithSupport`: joint planted-clique and support law.

## Main results

* `Papers.arxiv_2505_01990.dist_rejectFallbackPMF_tiltPMF_le`: TV distance to exact `tiltPMF`.
* `Papers.arxiv_2505_01990.relDensityLInf_plantedClique_approx_le`: pointwise density stability
  under dyadic parameter approximation.
* `Papers.arxiv_2505_01990.isPPTOn_pptHardcoreWithSupport`, `isPPTOn_pptHardcoreSampler`:
  uniform strict PPT certificates.
* `Papers.arxiv_2505_01990.eval_pptHardcoreSampler_props`: joint density and low-degree
  advantage guarantees.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset BigOperators Filter Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal Cslib.Probability.PMF RealInnerProductSpace

/-! ### Section 3: Bounded-Round Rejection Sampling, Pointwise Density, and `pptHardcoreSampler` -/

section RejectionAndHardcore

/-- Finite geometric sum `∑_{j=0}^{K-1} (1 - μ)^j`. -/
@[expose] def geoSum (μ : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ range K, (1 - μ) ^ j

/-- Exact identity `geoSum μ K * μ = 1 - (1 - μ)^K`. -/
theorem geoSum_mul (μ : ℝ) (K : ℕ) : geoSum μ K * μ = 1 - (1 - μ) ^ K := by
  induction K with
  | zero => simp [geoSum]
  | succ K ih =>
    rw [geoSum, sum_range_succ, add_mul]
    change geoSum μ K * μ + (1 - μ) ^ K * μ = _
    rw [ih, pow_succ]
    ring

/-- Universal bound `geoSum μ K ≤ K` for `μ ∈ [0, 1]`. -/
theorem geoSum_le {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (K : ℕ) : geoSum μ K ≤ (K : ℝ) := by
  calc geoSum μ K ≤ ∑ _j ∈ range K, (1 : ℝ) :=
        sum_le_sum fun j _ ↦ pow_le_one₀ (by linarith) (by linarith)
    _ = (K : ℝ) := by simp

/-- Nonnegativity of `geoSum μ K` for `μ ≤ 1`. -/
theorem geoSum_nonneg {μ : ℝ} (h1 : μ ≤ 1) (K : ℕ) : 0 ≤ geoSum μ K :=
  sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _

/-- Exact rejection-with-fallback PMF on any finite type `α` given base distribution `Q` and
per-sample acceptance probabilities `acc : α → ℝ` (`0 ≤ acc a ≤ 1`). -/
@[expose] noncomputable def rejectFallbackPMF {α : Type*} [Fintype α]
    (Q : PMF α) (acc : α → ℝ) (h0 : ∀ a, 0 ≤ acc a) (h1 : ∀ a, acc a ≤ 1) (K : ℕ) : PMF α :=
  let μ := expectPMF Q acc
  ⟨fun a ↦ ENNReal.ofReal ((Q a).toReal * (geoSum μ K * acc a + (1 - μ) ^ K)), by
    have hμ0 : 0 ≤ μ := expectPMF_nonneg Q h0
    have hμ1 : μ ≤ 1 := (expectPMF_mono Q h1).trans_eq (expectPMF_const Q 1)
    have hnn (a : α) : 0 ≤ (Q a).toReal * (geoSum μ K * acc a + (1 - μ) ^ K) :=
      mul_nonneg ENNReal.toReal_nonneg
        (add_nonneg (mul_nonneg (geoSum_nonneg hμ1 K) (h0 a)) (pow_nonneg (by linarith) K))
    have hsum : ∑ a : α, (Q a).toReal * (geoSum μ K * acc a + (1 - μ) ^ K) = 1 := by
      have hsplit : ∑ a : α, (Q a).toReal * (geoSum μ K * acc a + (1 - μ) ^ K) =
          geoSum μ K * expectPMF Q acc + (1 - μ) ^ K * ∑ a : α, (Q a).toReal := by
        simp only [expectPMF_eq_sum, mul_add, sum_add_distrib, mul_sum]
        congr 1
        · refine sum_congr rfl fun a _ ↦ by ring
        · refine sum_congr rfl fun a _ ↦ by ring
      rw [hsplit, Cslib.Probability.PMF.sum_toReal, mul_one]
      change geoSum μ K * μ + (1 - μ) ^ K = 1
      rw [geoSum_mul]; ring
    have hsumE : (∑ a : α, ENNReal.ofReal ((Q a).toReal * (geoSum μ K * acc a + (1 - μ) ^ K))) =
        1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hnn a, hsum, ENNReal.ofReal_one]
    rw [← hsumE]
    exact hasSum_fintype _⟩

/-- Exact real mass formula for `rejectFallbackPMF`. -/
theorem rejectFallbackPMF_toReal {α : Type*} [Fintype α]
    (Q : PMF α) (acc : α → ℝ) (h0 : ∀ a, 0 ≤ acc a) (h1 : ∀ a, acc a ≤ 1) (K : ℕ) (a : α) :
    (rejectFallbackPMF Q acc h0 h1 K a).toReal =
      (Q a).toReal * (geoSum (expectPMF Q acc) K * acc a + (1 - expectPMF Q acc) ^ K) := by
  have hμ1 : expectPMF Q acc ≤ 1 := (expectPMF_mono Q h1).trans_eq (expectPMF_const Q 1)
  exact ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg
    (add_nonneg (mul_nonneg (geoSum_nonneg hμ1 K) (h0 a)) (pow_nonneg (by linarith) K)))

/-- Universal pointwise density bound for `rejectFallbackPMF`: at most `K + 1` even when `μ = 0`. -/
theorem rejectFallbackPMF_density_le_succ {α : Type*} [Fintype α]
    (Q : PMF α) (acc : α → ℝ) (h0 : ∀ a, 0 ≤ acc a) (h1 : ∀ a, acc a ≤ 1) (K : ℕ) (a : α) :
    (rejectFallbackPMF Q acc h0 h1 K a).toReal ≤ ((K : ℝ) + 1) * (Q a).toReal := by
  rw [rejectFallbackPMF_toReal]
  have hμ0 : 0 ≤ expectPMF Q acc := expectPMF_nonneg Q h0
  have hμ1 : expectPMF Q acc ≤ 1 := (expectPMF_mono Q h1).trans_eq (expectPMF_const Q 1)
  have hgeo : geoSum (expectPMF Q acc) K * acc a ≤ (K : ℝ) :=
    (mul_le_of_le_one_right (geoSum_nonneg hμ1 K) (h1 a)).trans (geoSum_le hμ0 hμ1 K)
  have hpow : (1 - expectPMF Q acc) ^ K ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  nlinarith [ENNReal.toReal_nonneg (a := Q a)]

private theorem tiltPMF_toReal {α : Type*} [Fintype α] {Q : PMF α} {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hmean : 0 < expectPMF Q p) (a : α) :
    (tiltPMF Q p hp0 hmean a).toReal = (Q a).toReal * (p a / expectPMF Q p) := by
  change (ENNReal.ofReal ((Q a).toReal * p a / expectPMF Q p)).toReal = _
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hp0 a)) hmean.le),
    mul_div_assoc]

/-- Total variation distance between `rejectFallbackPMF Q acc K` and `tiltPMF Q p`. -/
theorem dist_rejectFallbackPMF_tiltPMF_le {α : Type*} [Fintype α]
    (Q : PMF α) (p acc : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (_hp1 : ∀ a, p a ≤ 1) (hmean : 0 < expectPMF Q p)
    (ha0 : ∀ a, 0 ≤ acc a) (ha1 : ∀ a, acc a ≤ 1)
    {εc : ℝ} (_hεc : 0 ≤ εc) (hclose : ∀ a, |acc a - p a| ≤ εc)
    (hμpos : 0 < expectPMF Q acc) (K : ℕ) :
    dist (rejectFallbackPMF Q acc ha0 ha1 K) (tiltPMF Q p hp0 hmean) ≤
      (1 - expectPMF Q acc) ^ K + εc / expectPMF Q p := by
  set μ := expectPMF Q acc
  set m := expectPMF Q p
  have hμ1 : μ ≤ 1 := (expectPMF_mono Q ha1).trans_eq (expectPMF_const Q 1)
  have hgeo_eq : geoSum μ K = (1 - (1 - μ) ^ K) / μ := by
    rw [eq_div_iff hμpos.ne']; exact geoSum_mul μ K
  have hμm : |μ - m| ≤ εc := by
    rw [show μ - m = expectPMF Q (fun a ↦ acc a - p a) by simp [μ, m, expectPMF_sub]]
    exact (abs_expectPMF_le Q _).trans (expectPMF_le_of_le Q hclose)
  rw [Cslib.Probability.PMF.dist_eq]
  have hterm (a : α) :
      |(rejectFallbackPMF Q acc ha0 ha1 K a).toReal - (tiltPMF Q p hp0 hmean a).toReal| ≤
        (Q a).toReal * ((1 - μ) ^ K * (acc a / μ + 1) +
          (|acc a - p a| / m + acc a * |m - μ| / (μ * m))) := by
    rw [rejectFallbackPMF_toReal, tiltPMF_toReal hp0 hmean, hgeo_eq, ← mul_sub, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hrew : (1 - (1 - μ) ^ K) / μ * acc a + (1 - μ) ^ K - p a / m =
        (1 - μ) ^ K * (1 - acc a / μ) + ((acc a - p a) / m + acc a * (m - μ) / (μ * m)) := by
      field_simp [hμpos.ne', hmean.ne']; ring
    rw [hrew]
    calc |(1 - μ) ^ K * (1 - acc a / μ) + ((acc a - p a) / m + acc a * (m - μ) / (μ * m))|
        ≤ |(1 - μ) ^ K * (1 - acc a / μ)| +
            (|(acc a - p a) / m| + |acc a * (m - μ) / (μ * m)|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ (1 - μ) ^ K * (acc a / μ + 1) +
            (|acc a - p a| / m + acc a * |m - μ| / (μ * m)) := by
          refine add_le_add ?_ ?_
          · rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith) K)]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) K)
            have hdiv : 0 ≤ acc a / μ := div_nonneg (ha0 a) hμpos.le
            rw [abs_le]; constructor <;> linarith
          · rw [abs_div, abs_of_pos hmean, abs_div, abs_mul, abs_of_nonneg (ha0 a),
              abs_of_pos (mul_pos hμpos hmean)]
  calc (∑ a : α, |(rejectFallbackPMF Q acc ha0 ha1 K a).toReal -
          (tiltPMF Q p hp0 hmean a).toReal|) / 2
      ≤ (∑ a : α, (Q a).toReal * ((1 - μ) ^ K * (acc a / μ + 1) +
          (|acc a - p a| / m + acc a * |m - μ| / (μ * m)))) / 2 :=
        div_le_div_of_nonneg_right (sum_le_sum fun a _ ↦ hterm a) (by norm_num)
    _ ≤ (∑ a : α, (Q a).toReal * ((1 - μ) ^ K * (acc a / μ + 1) +
          (εc / m + acc a * εc / (μ * m)))) / 2 := by
        refine div_le_div_of_nonneg_right (sum_le_sum fun a _ ↦ ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add ?_ ?_))
          ENNReal.toReal_nonneg
        · exact div_le_div_of_nonneg_right (hclose a) hmean.le
        · rw [abs_sub_comm] at hμm
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμm (ha0 a))
            (mul_pos hμpos hmean).le
    _ = (1 - μ) ^ K + εc / m := by
        have hsum1 : ∑ a : α, (Q a).toReal * ((1 - μ) ^ K * (acc a / μ + 1)) =
            2 * (1 - μ) ^ K := by
          have h1 : ∑ a : α, (Q a).toReal * ((1 - μ) ^ K * (acc a / μ + 1)) =
              (1 - μ) ^ K * (expectPMF Q acc / μ + ∑ a : α, (Q a).toReal) := by
            simp only [expectPMF_eq_sum, sum_div, mul_add, sum_add_distrib, mul_sum]
            congr 1 <;> refine sum_congr rfl fun a _ ↦ by ring
          rw [h1, Cslib.Probability.PMF.sum_toReal]
          change (1 - μ) ^ K * (μ / μ + 1) = _
          rw [div_self hμpos.ne']; ring
        have hsum2 : ∑ a : α, (Q a).toReal * (εc / m + acc a * εc / (μ * m)) =
            2 * (εc / m) := by
          have h1 : ∑ a : α, (Q a).toReal * (εc / m + acc a * εc / (μ * m)) =
              (εc / m) * (∑ a : α, (Q a).toReal) + expectPMF Q acc * εc / (μ * m) := by
            simp only [expectPMF_eq_sum, mul_add, sum_add_distrib, mul_sum, sum_mul, sum_div]
            congr 1 <;> refine sum_congr rfl fun a _ ↦ by ring
          rw [h1, Cslib.Probability.PMF.sum_toReal, mul_one]
          change εc / m + μ * εc / (μ * m) = _
          field_simp [hμpos.ne', hmean.ne']; ring
        have hsplit : ∑ a : α, (Q a).toReal * ((1 - μ) ^ K * (acc a / μ + 1) +
              (εc / m + acc a * εc / (μ * m))) =
            (∑ a : α, (Q a).toReal * ((1 - μ) ^ K * (acc a / μ + 1))) +
              ∑ a : α, (Q a).toReal * (εc / m + acc a * εc / (μ * m)) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun a _ ↦ by ring
        rw [hsplit, hsum1, hsum2]; ring

/-- Elementary relative-density bound `(1 + u)^k ≤ 1 / (1 - k * u)` when `k * u < 1`. -/
private theorem one_add_pow_mul_one_sub_le {u : ℝ} (hu : 0 ≤ u) :
    ∀ k : ℕ, (1 + u) ^ k * (1 - (k : ℝ) * u) ≤ 1
  | 0 => by simp
  | k + 1 => by
    have ih := one_add_pow_mul_one_sub_le hu k
    have hstep : (1 + u) * (1 - ((k + 1 : ℕ) : ℝ) * u) ≤ 1 - (k : ℝ) * u := by
      push_cast
      nlinarith [sq_nonneg u, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg u)]
    have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg (by linarith : 0 ≤ 1 + u) k)
    calc (1 + u) ^ (k + 1) * (1 - ((k + 1 : ℕ) : ℝ) * u)
        = (1 + u) ^ k * ((1 + u) * (1 - ((k + 1 : ℕ) : ℝ) * u)) := by rw [pow_succ]; ring
      _ ≤ (1 + u) ^ k * (1 - (k : ℝ) * u) := hmul
      _ ≤ 1 := ih

/-- Pointwise relative density stability of `plantedClique n q'` against `plantedClique n q`. -/
theorem relDensityLInf_plantedClique_approx_le (n : ℕ) {q q' ε : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hq'0 : 0 ≤ q') (hq'1 : q' ≤ 1)
    (hclose : |q' - q| ≤ ε)
    (hsmall : (n : ℝ) * (ε / min q (1 - q)) ≤ 1 / 2) :
    relDensityLInf (plantedClique n q' hq'0 hq'1) (plantedClique n q hq0.le hq1.le) ≤
      1 + 2 * (n : ℝ) * (ε / min q (1 - q)) := by
  set m := min q (1 - q)
  have hm : 0 < m := lt_min hq0 (sub_pos.mpr hq1)
  set u := ε / m
  have hu : 0 ≤ u := div_nonneg ((abs_nonneg _).trans hclose) hm.le
  have h1u : (1 + u) ^ n ≤ 1 + 2 * (n : ℝ) * u := by
    have hle := one_add_pow_mul_one_sub_le hu n
    have hpos : (1 : ℝ) / 2 ≤ 1 - (n : ℝ) * u := by linarith
    have h1 : (1 + u) ^ n ≤ 1 / (1 - (n : ℝ) * u) := (le_div_iff₀ (by linarith)).mpr hle
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have hnu0 : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg n) hu
    nlinarith [mul_nonneg hnu0 (show (0 : ℝ) ≤ 1 - 2 * ((n : ℝ) * u) by linarith)]
  have hbw (x : Fin n → Bool) :
      Cslib.BitString.bernoulliWeight q' x ≤ (1 + u) ^ n * Cslib.BitString.bernoulliWeight q x := by
    have hpow : (1 + u) ^ n = ∏ _i : Fin n, (1 + u) := by simp
    rw [Cslib.BitString.bernoulliWeight, Cslib.BitString.bernoulliWeight, hpow, ← prod_mul_distrib]
    have hfactor (i : Fin n) : (if x i = true then q' else 1 - q') ≤
        (1 + u) * (if x i = true then q else 1 - q) := by
      cases x i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmq : m ≤ 1 - q := min_le_right q (1 - q)
        have h1 : -(q' - q) ≤ ε := by linarith [(abs_le.mp hclose).1]
        have h2 : ε ≤ u * (1 - q) := by
          dsimp only [u]
          rw [div_mul_eq_mul_div, le_div_iff₀ hm]
          exact mul_le_mul_of_nonneg_left hmq ((abs_nonneg _).trans hclose)
        linarith
      · simp only [↓reduceIte]
        have hmq : m ≤ q := min_le_left q (1 - q)
        have h1 : q' - q ≤ ε := (abs_le.mp hclose).2
        have h2 : ε ≤ u * q := by
          dsimp only [u]
          rw [div_mul_eq_mul_div, le_div_iff₀ hm]
          exact mul_le_mul_of_nonneg_left hmq ((abs_nonneg _).trans hclose)
        linarith
    have hprod_le : ∀ s : Finset (Fin n),
        ∏ i ∈ s, (if x i = true then q' else 1 - q') ≤
          ∏ i ∈ s, (1 + u) * (if x i = true then q else 1 - q) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [prod_insert ha, prod_insert ha]
        exact mul_le_mul (hfactor a) ih (prod_nonneg fun i _ ↦ by split_ifs <;> linarith)
          (mul_nonneg (by linarith) (by split_ifs <;> linarith))
    exact hprod_le univ
  refine relDensityLInf_le_of_forall (by positivity) fun G ↦ ?_
  rw [plantedClique_eq_bind, plantedClique_eq_bind, Cslib.Probability.PMF.bind_apply_toReal,
    Cslib.Probability.PMF.bind_apply_toReal, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [bernoulliPi_toReal, bernoulliPi_toReal]
  have hbw_le : Cslib.BitString.bernoulliWeight q' x ≤
      (1 + 2 * (n : ℝ) * u) * Cslib.BitString.bernoulliWeight q x :=
    (hbw x).trans (mul_le_mul_of_nonneg_right h1u
      (prod_nonneg fun _ _ ↦ by split_ifs <;> linarith))
  have hmap_nn : 0 ≤ (((erdosRenyi n).map (plantClique x)) G).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- Uniform strict PPT `K_rej`-round rejection sampler with fresh fallback, tracking
`(xBits, gBits)`. -/
@[expose] noncomputable def pptRejectWithSupport (d : ℕ) (qNum : ℕ → ℕ → ℕ)
    (wP D_δ T S wCoin K_rej : ℕ → ℕ) (n : ℕ) (Wsum : List ℤ) :
    ProbComp (List Bool × List Bool) := do
  let subs := lowDegNonConstSubsets n d
  let res ← OracleComp.iterate (K_rej n)
    (fun st : Bool × (List Bool × List Bool) ↦ do
      let xg ← sampleApproxPlantedCliqueWithSupport n (wP n) (qNum n (wP n))
      let pNum := evalQuadDerivNum n (D_δ n) (T n * S n) subs Wsum xg.2
      let coinNum := (pNum * 2 ^ wCoin n) / (2 * (T n * S n))
      let b ← sampleApproxBernoulliBit (wCoin n) coinNum
      return if st.1 then st else (b, xg))
    (false, ([], []))
  let fb ← sampleApproxPlantedCliqueWithSupport n (wP n) (qNum n (wP n))
  return if res.1 then res.2 else fb

/-- Uniform strict PPT hardcore moment-matching sampler outputting `(xBits, gBits)`. -/
@[expose] noncomputable def pptHardcoreWithSupport (d : ℕ) (qNum : ℕ → ℕ → ℕ)
    (wP D_δ T S M_η wCoin K_rej : ℕ → ℕ) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let st ← pptRunSGD d qNum wP D_δ T S M_η n
  pptRejectWithSupport d qNum wP D_δ T S wCoin K_rej n st.2

/-- Two-stage bind characterization of `pptHardcoreWithSupport`. -/
theorem pptHardcoreWithSupport_eq_bind (d : ℕ) (qNum : ℕ → ℕ → ℕ)
    (wP D_δ T S M_η wCoin K_rej : ℕ → ℕ) (n : ℕ) :
    pptHardcoreWithSupport d qNum wP D_δ T S M_η wCoin K_rej n =
      (do
        let st ← pptRunSGD d qNum wP D_δ T S M_η n
        pptRejectWithSupport d qNum wP D_δ T S wCoin K_rej n st.2) :=
  rfl

/-- Uniform strict PPT hardcore moment-matching sampler outputting the graph bitstring `gBits`. -/
@[expose] noncomputable def pptHardcoreSampler (d : ℕ) (qNum : ℕ → ℕ → ℕ)
    (wP D_δ T S M_η wCoin K_rej : ℕ → ℕ) (n : ℕ) : ProbComp (List Bool) :=
  Prod.snd <$> pptHardcoreWithSupport d qNum wP D_δ T S M_η wCoin K_rej n

/-- Projection characterization of `pptHardcoreSampler`. -/
theorem pptHardcoreSampler_eq_map (d : ℕ) (qNum : ℕ → ℕ → ℕ)
    (wP D_δ T S M_η wCoin K_rej : ℕ → ℕ) (n : ℕ) :
    pptHardcoreSampler d qNum wP D_δ T S M_η wCoin K_rej n =
      Prod.snd <$> pptHardcoreWithSupport d qNum wP D_δ T S M_η wCoin K_rej n :=
  rfl

private theorem isPPTOn_pptRejectWithSupport (d : ℕ) {qNum : ℕ → ℕ → ℕ}
    {wP D_δ T S wCoin K_rej : ℕ → ℕ}
    (hqNum : ComputableInPolyTime (fun p : ℕ × ℕ ↦ qNum p.1 p.2)
      (encPair encUnary encUnary) encNat)
    (hwP : ComputableInPolyTime wP encUnary encUnary)
    (hD_δ : ComputableInPolyTime D_δ encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (hS : ComputableInPolyTime S encUnary encNat)
    (hwCoin : ComputableInPolyTime wCoin encUnary encUnary)
    (hK : ComputableInPolyTime K_rej encUnary encUnary) :
    IsPPTOn (encPair encUnary (encList encIntBin)) (encPair encBits encBits)
      (fun p : ℕ × List ℤ ↦ pptRejectWithSupport d qNum wP D_δ T S wCoin K_rej p.1 p.2) := by
  let encW := encList encIntBin
  let encIn := encPair encUnary encW
  let encXG := encPair encBits encBits
  let encSt := encPair encBool encXG
  have hsubs_pt := lowDegNonConstSubsets_polyTime d
  have hK' : ComputableInPolyTime (fun p : ℕ × List ℤ ↦ K_rej p.1) encIn encUnary :=
    (hK.comp (ComputableInPolyTime.fst encUnary encW)).of_enc_eq fun _ ↦ rfl
  have hinit : ComputableInPolyTime (fun _ : ℕ × List ℤ ↦ (false, (([] : List Bool),
    ([] : List Bool))))
      encIn encSt := ComputableInPolyTime.const _
  have hstep : IsPPTOn (encPair encIn encSt) encSt
      (fun pair : (ℕ × List ℤ) × (Bool × (List Bool × List Bool)) ↦ do
        let xg ← sampleApproxPlantedCliqueWithSupport pair.1.1 (wP pair.1.1)
          (qNum pair.1.1 (wP pair.1.1))
        let pNum := evalQuadDerivNum pair.1.1 (D_δ pair.1.1) (T pair.1.1 * S pair.1.1)
          (lowDegNonConstSubsets pair.1.1 d) pair.1.2 xg.2
        let coinNum := (pNum * 2 ^ wCoin pair.1.1) / (2 * (T pair.1.1 * S pair.1.1))
        let b ← sampleApproxBernoulliBit (wCoin pair.1.1) coinNum
        return if pair.2.1 then pair.2 else (b, xg)) := by
    let hP := encPair encIn encSt
    have hn : ComputableInPolyTime
        (fun pair : (ℕ × List ℤ) × (Bool × (List Bool × List Bool)) ↦ pair.1.1) hP encUnary :=
      ((ComputableInPolyTime.fst encUnary encW).comp
        (ComputableInPolyTime.fst encIn encSt)).of_enc_eq fun _ ↦ rfl
    have hwP' : ComputableInPolyTime
        (fun pair : (ℕ × List ℤ) × (Bool × (List Bool × List Bool)) ↦ wP pair.1.1) hP encUnary :=
      (hwP.comp hn).of_enc_eq fun _ ↦ rfl
    have hq' : ComputableInPolyTime
        (fun pair : (ℕ × List ℤ) × (Bool × (List Bool × List Bool)) ↦
          qNum pair.1.1 (wP pair.1.1)) hP encNat :=
      (hqNum.comp (hn.prod hwP')).of_enc_eq fun _ ↦ rfl
    have hXG : IsPPTOn hP encXG
        (fun pair : (ℕ × List ℤ) × (Bool × (List Bool × List Bool)) ↦
          sampleApproxPlantedCliqueWithSupport pair.1.1 (wP pair.1.1)
            (qNum pair.1.1 (wP pair.1.1))) :=
      isPPTOn_sampleApproxPlantedCliqueWithSupport.preprocess (hn.prod (hwP'.prod hq'))
    refine hXG.bind_with ?_
    let hM := encPair hP encXG
    let TM := ((ℕ × List ℤ) × (Bool × (List Bool × List Bool))) × (List Bool × List Bool)
    have hnM : ComputableInPolyTime (fun r : TM ↦ r.1.1.1) hM encUnary :=
      (hn.comp (ComputableInPolyTime.fst hP encXG)).of_enc_eq fun _ ↦ rfl
    have hWM : ComputableInPolyTime (fun r : TM ↦ r.1.1.2) hM encW :=
      ((ComputableInPolyTime.snd encUnary encW).comp
        ((ComputableInPolyTime.fst encIn encSt).comp
          (ComputableInPolyTime.fst hP encXG))).of_enc_eq fun _ ↦ rfl
    have hgM : ComputableInPolyTime (fun r : TM ↦ r.2.2) hM encBits :=
      ((ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd hP encXG)).of_enc_eq fun _ ↦ rfl
    have hTS : ComputableInPolyTime (fun r : TM ↦ T r.1.1.1 * S r.1.1.1) hM encNat :=
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.unary_to_binary.comp (hT.comp hnM))
        (hS.comp hnM)).of_enc_eq fun _ ↦ rfl
    have hpNum : ComputableInPolyTime
        (fun r : TM ↦ evalQuadDerivNum r.1.1.1 (D_δ r.1.1.1) (T r.1.1.1 * S r.1.1.1)
          (lowDegNonConstSubsets r.1.1.1 d) r.1.1.2 r.2.2) hM encNat :=
      (evalQuadDerivNum_polyTime.comp
        (hnM.prod ((hD_δ.comp hnM).prod (hTS.prod
          ((hsubs_pt.comp hnM).prod (hWM.prod hgM)))))).of_enc_eq fun _ ↦ rfl
    have hwC : ComputableInPolyTime (fun r : TM ↦ wCoin r.1.1.1) hM encUnary :=
      (hwCoin.comp hnM).of_enc_eq fun _ ↦ rfl
    have h2wC : ComputableInPolyTime (fun r : TM ↦ 2 ^ wCoin r.1.1.1) hM encNat :=
      (ComputableInPolyTime.binary_two_pow.comp hwC).of_enc_eq fun _ ↦ rfl
    have h2TS : ComputableInPolyTime (fun r : TM ↦ 2 * (T r.1.1.1 * S r.1.1.1)) hM encNat :=
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hTS).of_enc_eq fun _ ↦ rfl
    have hcoinNum : ComputableInPolyTime
        (fun r : TM ↦ (evalQuadDerivNum r.1.1.1 (D_δ r.1.1.1) (T r.1.1.1 * S r.1.1.1)
          (lowDegNonConstSubsets r.1.1.1 d) r.1.1.2 r.2.2 * 2 ^ wCoin r.1.1.1) /
          (2 * (T r.1.1.1 * S r.1.1.1))) hM encNat :=
      (ComputableInPolyTime.binary_div'
        (ComputableInPolyTime.binary_mul' hpNum h2wC) h2TS).of_enc_eq fun _ ↦ rfl
    have hcoin : IsPPTOn hM encBool
        (fun r : TM ↦ sampleApproxBernoulliBit (wCoin r.1.1.1)
          ((evalQuadDerivNum r.1.1.1 (D_δ r.1.1.1) (T r.1.1.1 * S r.1.1.1)
            (lowDegNonConstSubsets r.1.1.1 d) r.1.1.2 r.2.2 * 2 ^ wCoin r.1.1.1) /
            (2 * (T r.1.1.1 * S r.1.1.1)))) :=
      isPPTOn_sampleApproxBernoulliBit.preprocess (hwC.prod hcoinNum)
    let hE := encPair hM encBool
    have hstE : ComputableInPolyTime (fun z : TM × Bool ↦ z.1.1.2) hE encSt :=
      ((ComputableInPolyTime.snd encIn encSt).comp
        ((ComputableInPolyTime.fst hP encXG).comp
          (ComputableInPolyTime.fst hM encBool))).of_enc_eq fun _ ↦ rfl
    have hflagE : ComputableInPolyTime (fun z : TM × Bool ↦ z.1.1.2.1) hE encBool :=
      ((ComputableInPolyTime.fst encBool encXG).comp hstE).of_enc_eq fun _ ↦ rfl
    have hxgE : ComputableInPolyTime (fun z : TM × Bool ↦ z.1.2) hE encXG :=
      ((ComputableInPolyTime.snd hP encXG).comp
        (ComputableInPolyTime.fst hM encBool)).of_enc_eq fun _ ↦ rfl
    have hbE : ComputableInPolyTime (fun z : TM × Bool ↦ z.2) hE encBool :=
      ComputableInPolyTime.snd hM encBool
    have hpost : ComputableInPolyTime
        (fun z : TM × Bool ↦ if z.1.1.2.1 then z.1.1.2 else (z.2, z.1.2)) hE encSt :=
      (hflagE.ite' hstE (hbE.prod hxgE)).of_enc_eq fun _ ↦ rfl
    simpa only [bind_pure_comp] using hcoin.map_with hpost
  let inv : (ℕ × List ℤ) → ℕ → Bool × (List Bool × List Bool) → Prop := fun p _ st ↦
    st.2.1.length ≤ p.1 ∧ st.2.2.length ≤ p.1 * p.1
  let sizeB : (ℕ × List ℤ) → ℕ := fun p ↦ 2 * (p.1 + p.1 * p.1) + 10
  have hsize_pb : PolyBounded (fun p : ℕ × List ℤ ↦ (encIn p).length) sizeB := by
    have h1 : PolyBounded (fun p : ℕ × List ℤ ↦ (encIn p).length) (fun p ↦ p.1) := by
      refine PolyBounded.mono PolyBounded.self fun p ↦ ?_
      have h := length_le_encPair_left encUnary encW p
      simpa [encIn, encUnary_apply] using h
    exact ((PolyBounded.const 2).mul (h1.add (h1.mul h1))).add (.const 10)
  have hloop : IsPPTOn encIn encSt (fun p : ℕ × List ℤ ↦
      OracleComp.iterate (K_rej p.1)
        (fun st : Bool × (List Bool × List Bool) ↦ do
          let xg ← sampleApproxPlantedCliqueWithSupport p.1 (wP p.1) (qNum p.1 (wP p.1))
          let pNum := evalQuadDerivNum p.1 (D_δ p.1) (T p.1 * S p.1)
            (lowDegNonConstSubsets p.1 d) p.2 xg.2
          let coinNum := (pNum * 2 ^ wCoin p.1) / (2 * (T p.1 * S p.1))
          let b ← sampleApproxBernoulliBit (wCoin p.1) coinNum
          return if st.1 then st else (b, xg))
        (false, ([], []))) := by
    refine (IsPPTOn.iterateWith_spec (stateEncoding := encSt) hK' hinit hstep inv ?_ ?_
      hsize_pb ?_).1
    · intro p; simp [inv]
    · intro p _ st _ hst next hnext
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hnext
      obtain ⟨xg, hxg, hnext⟩ := hnext
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hnext
      obtain ⟨b, _, hpure⟩ := hnext
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpure
      subst hpure
      obtain ⟨_, _, hlaw⟩ :=
        eval_sampleApproxPlantedCliqueWithSupport p.1 (wP p.1) (qNum p.1 (wP p.1))
      rw [hlaw, PMF.mem_support_map_iff] at hxg
      obtain ⟨⟨x, G⟩, _, rfl⟩ := hxg
      by_cases hf : st.1
      · simpa [hf, inv] using hst
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, inv, List.length_ofFn, le_refl, true_and]
        have hlenG : (encodeGraphBits p.1 G).length = p.1 * p.1 := by
          simp [encodeGraphBits_eq_flatMap]
        omega
    · intro p _ st _ hinv
      simp only [encSt, encXG, length_encPair, encBool_apply, encBits_apply, List.length_singleton,
        sizeB]
      omega
  refine hloop.bind_with ?_
  have hn2 : ComputableInPolyTime (fun r : (ℕ × List ℤ) × (Bool × (List Bool × List Bool)) ↦ r.1.1)
      (encPair encIn encSt) encUnary :=
    ((ComputableInPolyTime.fst encUnary encW).comp
      (ComputableInPolyTime.fst encIn encSt)).of_enc_eq fun _ ↦ rfl
  have hwP2 : ComputableInPolyTime
      (fun r : (ℕ × List ℤ) × (Bool × (List Bool × List Bool)) ↦ wP r.1.1)
      (encPair encIn encSt) encUnary := (hwP.comp hn2).of_enc_eq fun _ ↦ rfl
  have hq2 : ComputableInPolyTime
      (fun r : (ℕ × List ℤ) × (Bool × (List Bool × List Bool)) ↦ qNum r.1.1 (wP r.1.1))
      (encPair encIn encSt) encNat := (hqNum.comp (hn2.prod hwP2)).of_enc_eq fun _ ↦ rfl
  have hfb : IsPPTOn (encPair encIn encSt) encXG
      (fun r : (ℕ × List ℤ) × (Bool × (List Bool × List Bool)) ↦
        sampleApproxPlantedCliqueWithSupport r.1.1 (wP r.1.1) (qNum r.1.1 (wP r.1.1))) :=
    isPPTOn_sampleApproxPlantedCliqueWithSupport.preprocess (hn2.prod (hwP2.prod hq2))
  let hF := encPair (encPair encIn encSt) encXG
  have hres : ComputableInPolyTime
      (fun z : ((ℕ × List ℤ) × (Bool × (List Bool × List Bool))) × (List Bool × List Bool) ↦
        z.1.2) hF encSt :=
    ((ComputableInPolyTime.snd encIn encSt).comp
      (ComputableInPolyTime.fst _ encXG)).of_enc_eq fun _ ↦ rfl
  have hpost : ComputableInPolyTime
      (fun z : ((ℕ × List ℤ) × (Bool × (List Bool × List Bool))) × (List Bool × List Bool) ↦
        if z.1.2.1 then z.1.2.2 else z.2) hF encXG :=
    (((ComputableInPolyTime.fst encBool encXG).comp hres).ite'
      ((ComputableInPolyTime.snd encBool encXG).comp hres)
      (ComputableInPolyTime.snd _ encXG)).of_enc_eq fun _ ↦ rfl
  simpa only [bind_pure_comp] using hfb.map_with hpost

/-- `pptHardcoreWithSupport` is uniformly strict PPT. -/
theorem isPPTOn_pptHardcoreWithSupport (d : ℕ) {qNum : ℕ → ℕ → ℕ}
    {wP D_δ T S M_η wCoin K_rej : ℕ → ℕ}
    (hqNum : ComputableInPolyTime (fun p : ℕ × ℕ ↦ qNum p.1 p.2)
      (encPair encUnary encUnary) encNat)
    (hwP : ComputableInPolyTime wP encUnary encUnary)
    (hD_δ : ComputableInPolyTime D_δ encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (hS : ComputableInPolyTime S encUnary encNat)
    (hM_η : ComputableInPolyTime M_η encUnary encNat)
    (hwCoin : ComputableInPolyTime wCoin encUnary encUnary)
    (hK : ComputableInPolyTime K_rej encUnary encUnary)
    (hM1 : ∀ n, 1 ≤ M_η n) :
    IsPPTOn encUnary (encPair encBits encBits)
      (pptHardcoreWithSupport d qNum wP D_δ T S M_η wCoin K_rej) := by
  unfold pptHardcoreWithSupport
  refine (isPPTOn_pptRunSGD d hqNum hwP hD_δ hT hS hM_η hM1).bind_with ?_
  have hrej := isPPTOn_pptRejectWithSupport d hqNum hwP hD_δ hT hS hwCoin hK
  have hpre : ComputableInPolyTime (fun r : ℕ × (List ℤ × List ℤ) ↦ (r.1, r.2.2))
      (encPair encUnary (encPair (encList encIntBin) (encList encIntBin)))
      (encPair encUnary (encList encIntBin)) :=
    (ComputableInPolyTime.fst encUnary _).prod
      ((ComputableInPolyTime.snd (encList encIntBin) (encList encIntBin)).comp
        (ComputableInPolyTime.snd encUnary _))
  exact hrej.preprocess hpre

/-- `pptHardcoreSampler` is uniformly strict PPT. -/
theorem isPPTOn_pptHardcoreSampler (d : ℕ) {qNum : ℕ → ℕ → ℕ}
    {wP D_δ T S M_η wCoin K_rej : ℕ → ℕ}
    (hqNum : ComputableInPolyTime (fun p : ℕ × ℕ ↦ qNum p.1 p.2)
      (encPair encUnary encUnary) encNat)
    (hwP : ComputableInPolyTime wP encUnary encUnary)
    (hD_δ : ComputableInPolyTime D_δ encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (hS : ComputableInPolyTime S encUnary encNat)
    (hM_η : ComputableInPolyTime M_η encUnary encNat)
    (hwCoin : ComputableInPolyTime wCoin encUnary encUnary)
    (hK : ComputableInPolyTime K_rej encUnary encUnary)
    (hM1 : ∀ n, 1 ≤ M_η n) :
    IsPPTOn encUnary encBits
      (pptHardcoreSampler d qNum wP D_δ T S M_η wCoin K_rej) :=
  (isPPTOn_pptHardcoreWithSupport d hqNum hwP hD_δ hT hS hM_η hwCoin hK hM1).map
    (ComputableInPolyTime.snd encBits encBits)

/-- Joint planted-clique distribution with support vector `(x, plantClique x G)`. -/
@[expose] noncomputable def plantedCliqueWithSupport (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    PMF ((Fin n → Bool) × GraphBits n) :=
  (bernoulliPi n q hq0 hq1).bind fun x ↦ (erdosRenyi n).map fun G ↦ (x, plantClique x G)

/-- Bind characterization of `plantedCliqueWithSupport`. -/
theorem plantedCliqueWithSupport_eq_bind (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    plantedCliqueWithSupport n q hq0 hq1 =
      (bernoulliPi n q hq0 hq1).bind fun x ↦ (erdosRenyi n).map fun G ↦ (x, plantClique x G) :=
  rfl

/-- Marginal of `plantedCliqueWithSupport` on the graph coordinate is `plantedClique`. -/
theorem plantedCliqueWithSupport_map_snd (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (plantedCliqueWithSupport n q hq0 hq1).map Prod.snd = plantedClique n q hq0 hq1 := by
  simp only [plantedCliqueWithSupport, plantedClique_eq_bind, PMF.map_bind, PMF.map_comp]
  rfl

/-- Injectivity of `encodeGraphBits n` on `GraphBits n`. -/
theorem encodeGraphBits_injective (n : ℕ) : Function.Injective (encodeGraphBits n) := by
  intro G₁ G₂ h
  funext e
  have h1 := congrArg (fun l : List Bool ↦ l.getD (e.1.1.val * n + e.1.2.val) false) h
  rw [encodeGraphBits_getD_fin, encodeGraphBits_getD_fin] at h1
  simpa only [e.2, ↓reduceDIte] using h1

/-- Exact evaluation of `pptRejectWithSupport` as `rejectFallbackPMF` on
`plantedCliqueWithSupport`. -/
theorem eval_pptRejectWithSupport_eq (d : ℕ) (qNum : ℕ → ℕ → ℕ)
    (wP D_δ T S wCoin K_rej : ℕ → ℕ) (n : ℕ) (Wsum : List ℤ) :
    let qApprox : ℝ := ((min (2 ^ wP n) (qNum n (wP n)) : ℕ) : ℝ) / ((2 ^ wP n : ℕ) : ℝ)
    let hq0 : 0 ≤ qApprox := by positivity
    let hq1 : qApprox ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ wP n : ℕ) : ℝ))]
      exact_mod_cast min_le_left _ _
    let Q := plantedCliqueWithSupport n qApprox hq0 hq1
    let accG (G : GraphBits n) : ℝ :=
      let pNum := evalQuadDerivNum n (D_δ n) (T n * S n) (lowDegNonConstSubsets n d) Wsum
        (encodeGraphBits n G)
      let coinNum := (pNum * 2 ^ wCoin n) / (2 * (T n * S n))
      ((min (2 ^ wCoin n) coinNum : ℕ) : ℝ) / ((2 ^ wCoin n : ℕ) : ℝ)
    have ha0 : ∀ p : (Fin n → Bool) × GraphBits n, 0 ≤ accG p.2 := fun _ ↦ by positivity
    have ha1 : ∀ p : (Fin n → Bool) × GraphBits n, accG p.2 ≤ 1 := fun _ ↦ by
      rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ wCoin n : ℕ) : ℝ))]
      exact_mod_cast min_le_left _ _
    ProbComp.eval (pptRejectWithSupport d qNum wP D_δ T S wCoin K_rej n Wsum) =
      (rejectFallbackPMF Q (fun p ↦ accG p.2) ha0 ha1 (K_rej n)).map
        fun p ↦ (List.ofFn p.1, encodeGraphBits n p.2) := by
  intro qApprox hq0 hq1 Q accG ha0 ha1
  let enc (p : (Fin n → Bool) × GraphBits n) : List Bool × List Bool :=
    (List.ofFn p.1, encodeGraphBits n p.2)
  have henc_inj : Function.Injective enc := fun p₁ p₂ h ↦ by
    have h1 : List.ofFn p₁.1 = List.ofFn p₂.1 := (Prod.mk.inj h).1
    have h2 : encodeGraphBits n p₁.2 = encodeGraphBits n p₂.2 := (Prod.mk.inj h).2
    exact Prod.ext (List.ofFn_injective h1) (encodeGraphBits_injective n h2)
  have hQ_eval : ProbComp.eval (sampleApproxPlantedCliqueWithSupport n (wP n) (qNum n (wP n))) =
      Q.map enc := by
    obtain ⟨hq0', hq1', hlaw⟩ := eval_sampleApproxPlantedCliqueWithSupport n (wP n) (qNum n (wP n))
    exact hlaw
  set μ := expectPMF Q (fun p ↦ accG p.2)
  have hμ0 : 0 ≤ μ := expectPMF_nonneg Q ha0
  have hμ1 : μ ≤ 1 := (expectPMF_mono Q ha1).trans_eq (expectPMF_const Q 1)
  -- Track the exact PMF of the `k`-round rejection loop.
  let stepProg (st : Bool × (List Bool × List Bool)) : ProbComp (Bool × (List Bool × List Bool)) :=
    do
    let xg ← sampleApproxPlantedCliqueWithSupport n (wP n) (qNum n (wP n))
    let pNum := evalQuadDerivNum n (D_δ n) (T n * S n) (lowDegNonConstSubsets n d) Wsum xg.2
    let coinNum := (pNum * 2 ^ wCoin n) / (2 * (T n * S n))
    let b ← sampleApproxBernoulliBit (wCoin n) coinNum
    return if st.1 then st else (b, xg)
  have htoOM_ne_top : ∀ (ν : PMF (Bool × List Bool × List Bool))
      (s : Set (Bool × List Bool × List Bool)), ν.toOuterMeasure s ≠ ⊤ := by
    intro ν s
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ν.toOuterMeasure s ≤ ν.toOuterMeasure Set.univ := ν.toOuterMeasure.mono (Set.subset_univ s)
      _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp [ν.tsum_coe]
  have hloop_law (k : ℕ) :
      (∀ p : (Fin n → Bool) × GraphBits n,
        (ProbComp.eval (OracleComp.iterate k stepProg (false, ([], []))) (true, enc p)).toReal =
          (Q p).toReal * (geoSum μ k * accG p.2)) ∧
      (∀ xg : List Bool × List Bool,
        (∀ p, enc p ≠ xg) →
        ProbComp.eval (OracleComp.iterate k stepProg (false, ([], []))) (true, xg) = 0) ∧
      ((ProbComp.eval (OracleComp.iterate k stepProg (false, ([], [])))).toOuterMeasure
        {st | st.1 = false}).toReal = (1 - μ) ^ k := by
    have hstep_true (xg : List Bool × List Bool) :
        ProbComp.eval (stepProg (true, xg)) = PMF.pure (true, xg) := by
      simp only [stepProg, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
      have hconst (m : ℕ) :
          (ProbComp.eval (sampleApproxBernoulliBit (wCoin n) m)).bind
            (fun _ ↦ PMF.pure (true, xg)) = PMF.pure (true, xg) := by
        simp
      simp_rw [hconst]
      simp
    have hstep_false (xg₀ : List Bool × List Bool) :
        ProbComp.eval (stepProg (false, xg₀)) =
          Q.bind fun p ↦ (bernoulliPMF (accG p.2) (ha0 p) (ha1 p)).map fun b ↦ (b, enc p) := by
      simp only [stepProg, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        hQ_eval, PMF.bind_map]
      congr 1; funext p
      obtain ⟨h0', h1', hb⟩ := eval_sampleApproxBernoulliBit (wCoin n)
        ((evalQuadDerivNum n (D_δ n) (T n * S n) (lowDegNonConstSubsets n d) Wsum
          (encodeGraphBits n p.2) * 2 ^ wCoin n) / (2 * (T n * S n)))
      simp only [Function.comp_apply, enc, hb]
      rfl
    have hfalse_mass (xg₀ : List Bool × List Bool) :
        ((ProbComp.eval (stepProg (false, xg₀))).toOuterMeasure {st | st.1 = false}).toReal =
          1 - μ := by
      rw [hstep_false, PMF.toOuterMeasure_bind_apply]
      have hterm (p : (Fin n → Bool) × GraphBits n) :
          ((bernoulliPMF (accG p.2) (ha0 p) (ha1 p)).map fun b ↦ (b, enc p)).toOuterMeasure
            {st | st.1 = false} = ENNReal.ofReal (1 - accG p.2) := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_single (false, enc p)]
        · rw [Set.indicator_of_mem (show ((false, enc p) : Bool × List Bool × List Bool).1 = false
            from rfl), PMF.map_apply, tsum_fintype, Fintype.sum_bool]
          simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
          rfl
        · intro st hne
          by_cases hs : st.1 = false
          · rw [Set.indicator_of_mem hs, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
            have h1 : st ≠ (true, enc p) := fun h ↦ by rw [h] at hs; simp at hs
            simp [h1, hne]
          · simp [Set.indicator_of_notMem, hs]
      have hts : (∑' p, Q p * (((bernoulliPMF (accG p.2) (ha0 p) (ha1 p)).map
          fun b ↦ (b, enc p)).toOuterMeasure {st | st.1 = false})) =
          ENNReal.ofReal (1 - μ) := by
        rw [tsum_fintype]
        simp_rw [hterm]
        have h1 : ∑ p : (Fin n → Bool) × GraphBits n, Q p * ENNReal.ofReal (1 - accG p.2) =
            ENNReal.ofReal (∑ p : (Fin n → Bool) × GraphBits n, (Q p).toReal * (1 - accG p.2)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦
            mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (ha1 p))]
          refine sum_congr rfl fun p _ ↦ ?_
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Q.apply_ne_top p)]
        rw [h1]
        congr 1
        simp_rw [mul_sub, mul_one, sum_sub_distrib, Cslib.Probability.PMF.sum_toReal]
        rfl
      rw [hts, ENNReal.toReal_ofReal (by linarith)]
    induction k with
    | zero =>
      refine ⟨fun p ↦ ?_, fun xg _ ↦ ?_, ?_⟩
      · simp [OracleComp.iterate_zero, ProbComp.eval_pure, geoSum]
      · simp [OracleComp.iterate_zero, ProbComp.eval_pure]
      · simp [OracleComp.iterate_zero, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      set ν := ProbComp.eval (OracleComp.iterate k stepProg (false, ([], [])))
      have hF_eq : ∑' st : Bool × (List Bool × List Bool),
            (if st.1 = false then ν st else 0) = ENNReal.ofReal ((1 - μ) ^ k) := by
        have h1 : (ν.toOuterMeasure {st | st.1 = false}) =
            ∑' st : Bool × (List Bool × List Bool), if st.1 = false then ν st else 0 := by
          rw [PMF.toOuterMeasure_apply]
          exact tsum_congr fun st ↦ by by_cases h : st.1 = false <;> simp [h]
        rw [← h1, ← ih3, ENNReal.ofReal_toReal (htoOM_ne_top ν _)]
      refine ⟨fun p ↦ ?_, fun xg hxg ↦ ?_, ?_⟩
      · rw [OracleComp.iterate_succ, ProbComp.eval_bind, PMF.bind_apply]
        have hsplit (st : Bool × (List Bool × List Bool)) :
            ν st * ProbComp.eval (stepProg st) (true, enc p) =
              (if st = (true, enc p) then ν (true, enc p) else 0) +
              (if st.1 = false then ν st else 0) * (Q p * ENNReal.ofReal (accG p.2)) := by
          rcases st with ⟨flag, xg⟩
          cases flag
          · simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
            congr 1
            rw [hstep_false, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single p]
            · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
              simp only [Prod.mk.injEq, ↓reduceIte, Bool.true_eq_false, false_and, add_zero]
              rfl
            · intro p' _ hp'
              have hne : enc p ≠ enc p' := fun h ↦ hp' (henc_inj h).symm
              simp [PMF.map_apply, tsum_fintype, hne]
            · intro h; exact False.elim (h (mem_univ _))
          · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero, hstep_true]
            by_cases h : xg = enc p
            · subst h; simp
            · rw [PMF.pure_apply_of_ne _ _ (fun heq ↦ h (Prod.mk.inj heq).2.symm), mul_zero]
              simp [h]
        rw [tsum_congr hsplit]
        rw [tsum_add, tsum_ite_eq, ENNReal.tsum_mul_right, hF_eq]
        rw [ENNReal.toReal_add (ν.apply_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top (Q.apply_ne_top p) ENNReal.ofReal_ne_top)),
          ih1 p, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg (by linarith) k),
          ENNReal.toReal_ofReal (ha0 p)]
        conv_rhs => rw [geoSum, sum_range_succ]
        change (Q p).toReal * (geoSum μ k * accG p.2) + _ =
          (Q p).toReal * ((geoSum μ k + (1 - μ) ^ k) * accG p.2)
        ring
      · rw [OracleComp.iterate_succ, ProbComp.eval_bind, PMF.bind_apply]
        refine tsum_eq_zero_iff.mpr fun st ↦ ?_
        rcases st with ⟨flag, xg'⟩
        cases flag
        · rw [hstep_false, PMF.bind_apply]
          have h0 : ∑' p, Q p * ((bernoulliPMF (accG p.2) (ha0 p) (ha1 p)).map
              fun b ↦ (b, enc p)) (true, xg) = 0 :=
            tsum_eq_zero_iff.mpr fun p ↦ by
              simp [PMF.map_apply, tsum_fintype, (hxg p).symm]
          rw [h0, mul_zero]
        · rw [hstep_true]
          by_cases h : xg' = xg
          · rw [h, ih2 xg hxg, zero_mul]
          · rw [PMF.pure_apply_of_ne _ _ (fun heq ↦ h (Prod.mk.inj heq).2.symm), mul_zero]
      · rw [OracleComp.iterate_succ, ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply]
        have hterm (st : Bool × (List Bool × List Bool)) :
            ν st * (ProbComp.eval (stepProg st)).toOuterMeasure {s | s.1 = false} =
              (if st.1 = false then ν st else 0) * ENNReal.ofReal (1 - μ) := by
          rcases st with ⟨flag, xg⟩
          cases flag
          · simp only [↓reduceIte]
            congr 1
            rw [← hfalse_mass xg,
              ENNReal.ofReal_toReal (htoOM_ne_top (ProbComp.eval (stepProg (false, xg))) _)]
          · rw [hstep_true, PMF.toOuterMeasure_pure_apply]
            simp
        rw [tsum_congr hterm]
        rw [ENNReal.tsum_mul_right, hF_eq, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) k),
          ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by linarith) k) (by linarith)), pow_succ]
  -- Combine loop output with fresh fallback draw.
  obtain ⟨hL1, hL2, hL3⟩ := hloop_law (K_rej n)
  set ν := ProbComp.eval (OracleComp.iterate (K_rej n) stepProg (false, ([], [])))
  have hF_eq : ∑' st : Bool × (List Bool × List Bool),
        (if st.1 = false then ν st else 0) = ENNReal.ofReal ((1 - μ) ^ K_rej n) := by
    have h1 : (ν.toOuterMeasure {st | st.1 = false}) =
        ∑' st : Bool × (List Bool × List Bool), if st.1 = false then ν st else 0 := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun st ↦ by by_cases h : st.1 = false <;> simp [h]
    rw [← h1, ← hL3, ENNReal.ofReal_toReal (htoOM_ne_top ν _)]
  ext xg
  rw [pptRejectWithSupport, ProbComp.eval_bind, PMF.bind_apply]
  have hrhs_eq :
      ((rejectFallbackPMF Q (fun p ↦ accG p.2) ha0 ha1 (K_rej n)).map
        fun p ↦ (List.ofFn p.1, encodeGraphBits n p.2)) xg =
      ∑ p' : (Fin n → Bool) × GraphBits n,
        if xg = enc p' then rejectFallbackPMF Q (fun p ↦ accG p.2) ha0 ha1 (K_rej n) p' else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    exact sum_congr rfl fun p' _ ↦ by dsimp only [enc]; split_ifs <;> rfl
  rw [hrhs_eq]
  have hinner (st : Bool × (List Bool × List Bool)) :
      ν st * ProbComp.eval (do
          let fb ← sampleApproxPlantedCliqueWithSupport n (wP n) (qNum n (wP n))
          return if st.1 then st.2 else fb) xg =
        (if st = (true, xg) then ν (true, xg) else 0) +
        (if st.1 = false then ν st else 0) * (Q.map enc xg) := by
    rcases st with ⟨flag, xg'⟩
    cases flag
    · simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte, zero_add,
        ProbComp.eval_bind, ProbComp.eval_pure, hQ_eval]
      congr 1
      change ((Q.map enc).bind PMF.pure) xg = _
      simp
    · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero, ProbComp.eval_bind,
        ProbComp.eval_pure]
      have hconst : (ProbComp.eval (sampleApproxPlantedCliqueWithSupport n (wP n)
          (qNum n (wP n)))).bind (fun _ ↦ PMF.pure xg') = PMF.pure xg' := by
        simp
      rw [hconst]
      by_cases h : xg' = xg
      · subst h; simp
      · rw [PMF.pure_apply_of_ne _ _ (Ne.symm h), mul_zero]
        simp [h]
  rw [tsum_congr hinner]
  rw [tsum_add, tsum_ite_eq, ENNReal.tsum_mul_right, hF_eq]
  by_cases hex : ∃ p, enc p = xg
  · obtain ⟨p, rfl⟩ := hex
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte]
      have hQmap : (Q.map enc) (enc p) = Q p := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single p]
        · simp
        · intro p' _ hp'; simp [show enc p ≠ enc p' from fun h ↦ hp' (henc_inj h).symm]
        · intro h; exact False.elim (h (mem_univ _))
      rw [hQmap]
      refine (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.add_ne_top.mpr ⟨ν.apply_ne_top _, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (Q.apply_ne_top p)⟩) (PMF.apply_ne_top _ _)).mp ?_
      rw [ENNReal.toReal_add (ν.apply_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Q.apply_ne_top p)), hL1 p, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (by linarith) _), rejectFallbackPMF_toReal]
      ring
    · intro p' _ hp'; simp [show enc p ≠ enc p' from fun h ↦ hp' (henc_inj h).symm]
    · intro h; exact False.elim (h (mem_univ _))
  · push Not at hex
    have hQmap0 : (Q.map enc) xg = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact sum_eq_zero fun p _ ↦ by simp [(hex p).symm]
    rw [hL2 xg hex, hQmap0, mul_zero, add_zero]
    symm
    exact sum_eq_zero fun p _ ↦ by simp [(hex p).symm]

/-- Convexity of `familyAdv` on a subspace with orthonormal basis: the advantage of a mixture
`μ.bind K` is at most the expectation of `familyAdv (K s) N V`. -/
theorem familyAdv_bind_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] {N : PMF Ω}
    {V : Submodule ℝ (Ω → ℝ)} {q : ℝ} (hV : TractableBasis N V q)
    (μ : PMF ι) (K : ι → PMF Ω) :
    familyAdv (μ.bind K) N (V : Set (Ω → ℝ)) ≤
      expectPMF μ fun s ↦ familyAdv (K s) N (V : Set (Ω → ℝ)) := by
  rw [familyAdv_eq_sqrt_sum_sq hV.basis_zero hV.orthonormal hV.span_eq]
  let v (Q : PMF Ω) : EuclideanSpace ℝ (Fin hV.dim) :=
    WithLp.toLp 2 fun i ↦ expectPMF Q (hV.basis i.succ)
  have hv_norm (Q : PMF Ω) : ‖v Q‖ =
      Real.sqrt (∑ i : Fin hV.dim, expectPMF Q (hV.basis i.succ) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1; refine sum_congr rfl fun i _ ↦ by simp [v]
  have hv_bind : v (μ.bind K) = ∑ s : ι, (μ s).toReal • v (K s) := by
    ext i
    change expectPMF (μ.bind K) (hV.basis i.succ) = (∑ s : ι, (μ s).toReal • v (K s)).ofLp i
    rw [expectPMF_bind, WithLp.ofLp_sum, Finset.sum_apply]
    refine sum_congr rfl fun s _ ↦ ?_
    simp [v]
  rw [← hv_norm, hv_bind]
  calc ‖∑ s : ι, (μ s).toReal • v (K s)‖
      ≤ ∑ s : ι, ‖(μ s).toReal • v (K s)‖ := norm_sum_le _ _
    _ = ∑ s : ι, (μ s).toReal * ‖v (K s)‖ := by
        refine sum_congr rfl fun s _ ↦ by rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    _ = expectPMF μ fun s ↦ familyAdv (K s) N (V : Set (Ω → ℝ)) := by
        refine sum_congr rfl fun s _ ↦ ?_
        rw [hv_norm, ← familyAdv_eq_sqrt_sum_sq hV.basis_zero hV.orthonormal hV.span_eq]

private theorem familyAdv_lowDeg_of_dist_le (n d : ℕ) (P₁ P₂ : PMF (GraphBits n))
    {errC δ_eff : ℝ} (herrC : 0 ≤ errC) (hdist : dist P₁ P₂ ≤ errC)
    (hadv₂ : familyAdv P₂ (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤ δ_eff) :
    familyAdv P₁ (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
      δ_eff + 2 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) * errC := by
  set q_tr : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) ^ d
  have hq_tr1 : 1 ≤ q_tr :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos (n ^ 2) : (1 : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ))
  rw [familyAdv_eq_sqrt_sum_sq (lowDegTractableBasis n d).basis_zero
    (lowDegTractableBasis n d).orthonormal (lowDegTractableBasis n d).span_eq] at hadv₂ ⊢
  let v1 : EuclideanSpace ℝ (Fin (lowDegTractableBasis n d).dim) :=
    WithLp.toLp 2 fun i ↦ expectPMF P₁ ((lowDegTractableBasis n d).basis i.succ)
  let v2 : EuclideanSpace ℝ (Fin (lowDegTractableBasis n d).dim) :=
    WithLp.toLp 2 fun i ↦ expectPMF P₂ ((lowDegTractableBasis n d).basis i.succ)
  have hv1 : ‖v1‖ = Real.sqrt (∑ i : Fin (lowDegTractableBasis n d).dim,
      expectPMF P₁ ((lowDegTractableBasis n d).basis i.succ) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1; exact sum_congr rfl fun i _ ↦ by simp [v1]
  have hv2 : ‖v2‖ = Real.sqrt (∑ i : Fin (lowDegTractableBasis n d).dim,
      expectPMF P₂ ((lowDegTractableBasis n d).basis i.succ) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1; exact sum_congr rfl fun i _ ↦ by simp [v2]
  have hdiff_le : ‖v1 - v2‖ ≤ 2 * q_tr * errC := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord (i : Fin (lowDegTractableBasis n d).dim) : ‖(v1 - v2).ofLp i‖ ≤ 2 * errC := by
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      change |expectPMF P₁ ((lowDegTractableBasis n d).basis i.succ) -
        expectPMF P₂ ((lowDegTractableBasis n d).basis i.succ)| ≤ 2 * errC
      have hhalf := abs_expectPMF_sub_le_dist P₁ P₂
        (fun G ↦ (1 / 2 : ℝ) * (lowDegTractableBasis n d).basis i.succ G) fun G ↦ by
        have h1 : |(lowDegTractableBasis n d).basis i.succ G| = 1 := by
          rw [← graphChiInt_lowDegNonConstSubsets n d i G, ← Int.cast_abs, Int.abs_eq_natAbs,
            Int.cast_natCast, natAbs_graphChiInt, Nat.cast_one]
        rw [abs_mul, h1, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [expectPMF_const_mul, expectPMF_const_mul, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hhalf
      linarith
    calc ∑ i : Fin (lowDegTractableBasis n d).dim, ‖(v1 - v2).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin (lowDegTractableBasis n d).dim, (2 * errC) ^ 2 :=
          sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = ((lowDegTractableBasis n d).dim : ℝ) * (2 * errC) ^ 2 := by simp
      _ ≤ q_tr ^ 2 * (2 * errC) ^ 2 :=
          mul_le_mul_of_nonneg_right ((lowDegTractableBasis n d).dim_le.trans (by nlinarith))
            (sq_nonneg _)
      _ = (2 * q_tr * errC) ^ 2 := by ring
  rw [← hv1]
  have htri : ‖v1‖ ≤ ‖v1 - v2‖ + ‖v2‖ := by
    have := norm_add_le (v1 - v2) v2; rwa [sub_add_cancel] at this
  linarith [hv2]

private theorem familyAdv_lowDeg_le_q (n d : ℕ) (P : PMF (GraphBits n)) :
    familyAdv P (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
      ((n ^ 2 + 1 : ℕ) : ℝ) ^ d := by
  set q_tr : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) ^ d
  have hq_tr1 : 1 ≤ q_tr :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos (n ^ 2) : (1 : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ))
  rw [familyAdv_eq_sqrt_sum_sq (lowDegTractableBasis n d).basis_zero
    (lowDegTractableBasis n d).orthonormal (lowDegTractableBasis n d).span_eq]
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  calc ∑ i : Fin (lowDegTractableBasis n d).dim,
        expectPMF P ((lowDegTractableBasis n d).basis i.succ) ^ 2
      ≤ ∑ _i : Fin (lowDegTractableBasis n d).dim, (1 : ℝ) := by
        refine sum_le_sum fun i _ ↦ ?_
        have habs : |expectPMF P ((lowDegTractableBasis n d).basis i.succ)| ≤ 1 := by
          refine (abs_expectPMF_le _ _).trans (expectPMF_le_of_le _ fun G ↦ ?_)
          rw [← graphChiInt_lowDegNonConstSubsets n d i G, ← Int.cast_abs,
            Int.abs_eq_natAbs, Int.cast_natCast, natAbs_graphChiInt, Nat.cast_one]
        rw [← sq_abs]
        nlinarith [abs_nonneg (expectPMF P ((lowDegTractableBasis n d).basis i.succ))]
    _ = ((lowDegTractableBasis n d).dim : ℝ) := by simp
    _ ≤ q_tr ^ 2 := (lowDegTractableBasis n d).dim_le.trans (by nlinarith)

private theorem relDensityLInf_map_snd_le {α β : Type*} [Finite α] [Finite β]
    (P Q : PMF (α × β)) {C : ℝ} (hC : 0 ≤ C) (hpt : ∀ p, (P p).toReal ≤ C * (Q p).toReal) :
    relDensityLInf (P.map Prod.snd) (Q.map Prod.snd) ≤ C := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine relDensityLInf_le_of_forall hC fun b ↦ ?_
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
    ENNReal.toReal_sum (fun p _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
    ENNReal.toReal_sum (fun p _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
    mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  by_cases hb : b = p.2
  · simp only [hb, ↓reduceIte]; exact hpt p
  · simp [hb]

/-- Master semantic guarantee for `pptHardcoreWithSupport` / `pptHardcoreSampler`:
under the hypotheses of `thm:general-2` on `P_approx = plantedClique n qApprox`, produces exact
joint PMF `P_alg_sup` and graph marginal `P_alg` realizing `pptHardcoreWithSupport` and
`pptHardcoreSampler` with explicit pointwise density and low-degree advantage bounds. -/
theorem eval_pptHardcoreSampler_props (d : ℕ) (qNum : ℕ → ℕ → ℕ)
    (wP D_δ T S M_η wCoin K_rej : ℕ → ℕ) (n : ℕ)
    (hD : 0 < D_δ n) (hT : 0 < T n) (hS : 0 < S n) (hM : 0 < M_η n)
    {c : ℝ} (hc : 1 ≤ c)
    (hhyp : ∀ f ∈ lowDegreeGraphs n d,
      l8NormPMF (erdosRenyi n) f ≤ c ^ ((1 : ℝ) / 4) * l4NormPMF (erdosRenyi n) f)
    {qApprox : ℝ}
    (hq_eq : qApprox = ((min (2 ^ wP n) (qNum n (wP n)) : ℕ) : ℝ) / ((2 ^ wP n : ℕ) : ℝ))
    (hq0 : 0 ≤ qApprox) (hq1 : qApprox ≤ 1)
    (hadv4 : familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
        (pointwisePow (lowDegreeGraphs n d) 4 : Set (GraphBits n → ℝ)) ≤ 1 / (8 * c))
    {β : ℝ} (hβ : 0 < β)
    (hcoin_small : 1 / ((2 ^ wCoin n : ℕ) : ℝ) ≤ 1 / 8)
    (hsgd_budget :
      let q_tr : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) ^ d
      let δ_eff : ℝ := 1 / (D_δ n : ℝ)
      let B : ℝ := 4 * c + 1
      let K_g : ℝ := q_tr ^ 3
      let R : ℝ := q_tr ^ 3 / δ_eff
      let δ' : ℝ := δ_eff ^ 2 / (18 * R)
      let η : ℝ := 1 / (M_η n : ℝ)
      let εq : ℝ := q_tr / (S n : ℝ)
      (B ^ 2 + (T n : ℝ) * (η * K_g + εq) ^ 2 +
        2 * (T n : ℝ) * εq * (B + (T n : ℝ) * (η * K_g + εq))) /
        (2 * η * (T n : ℝ) * δ') ≤ β) :
    let q_tr : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) ^ d
    let δ_eff : ℝ := 1 / (D_δ n : ℝ)
    let P_approx := plantedClique n qApprox hq0 hq1
    let Q_approx := plantedCliqueWithSupport n qApprox hq0 hq1
    let ε₁ := familyAdv P_approx (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ))
    let errC := (3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)
    ∃ P_alg_sup : PMF ((Fin n → Bool) × GraphBits n),
      ProbComp.eval (pptHardcoreWithSupport d qNum wP D_δ T S M_η wCoin K_rej n) =
        P_alg_sup.map (fun p ↦ (List.ofFn p.1, encodeGraphBits n p.2)) ∧
      ProbComp.eval (pptHardcoreSampler d qNum wP D_δ T S M_η wCoin K_rej n) =
        (P_alg_sup.map Prod.snd).map (encodeGraphBits n) ∧
      (∀ p, (P_alg_sup p).toReal ≤
        ((if ε₁ ≤ δ_eff then ((K_rej n : ℝ) + 1)
          else (1 + 14 * c * ε₁) + 2 * errC + β * ((K_rej n : ℝ) + 1)) * (Q_approx p).toReal)) ∧
      (δ_eff ≤ ε₁ →
        relDensityLInf P_alg_sup Q_approx ≤
          (1 + 14 * c * ε₁) + 2 * errC + β * ((K_rej n : ℝ) + 1) ∧
        relDensityLInf (P_alg_sup.map Prod.snd) P_approx ≤
          (1 + 14 * c * ε₁) + 2 * errC + β * ((K_rej n : ℝ) + 1) ∧
        familyAdv (P_alg_sup.map Prod.snd) (erdosRenyi n)
          (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
          δ_eff + 2 * q_tr * errC + β * q_tr) := by
  subst hq_eq
  intro q_tr δ_eff P_approx Q_approx ε₁ errC
  have hDR : (0 : ℝ) < (D_δ n : ℝ) := Nat.cast_pos.mpr hD
  have hSR : (0 : ℝ) < (S n : ℝ) := Nat.cast_pos.mpr hS
  have hTR : (0 : ℝ) < (T n : ℝ) := Nat.cast_pos.mpr hT
  have hMR : (0 : ℝ) < (M_η n : ℝ) := Nat.cast_pos.mpr hM
  have hδ_eff : 0 < δ_eff := by positivity
  have hq_tr1 : 1 ≤ q_tr := by
    have : (1 : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n ^ 2)
    exact one_le_pow₀ this
  let hV := lowDegTractableBasis n d
  let σ : SmoothReLU δ_eff (1 / δ_eff) := quadSmooth hδ_eff
  have hsupp : P_approx.support ⊆ (erdosRenyi n).support := fun G _ ↦ by
    simp [erdosRenyi_eq_uniform]
  have hQ_snd : Q_approx.map Prod.snd = P_approx := plantedCliqueWithSupport_map_snd n hq0 hq1
  -- Define `P_alg_sup` as the mixture of `rejectFallbackPMF` over `S_tr ~ iidPMF (T n) P_approx`.
  let intFold (S_tr : Fin (T n) → GraphBits n) : List ℤ × List ℤ :=
    (List.ofFn S_tr).foldl
      (fun st G ↦ sgdIntStep n (D_δ n) (S n) (M_η n) (lowDegNonConstSubsets n d) st
        (encodeGraphBits n G))
      (List.replicate (lowDegNonConstSubsets n d).length 0,
       List.replicate (lowDegNonConstSubsets n d).length 0)
  let accG (Wsum : List ℤ) (G : GraphBits n) : ℝ :=
    let pNum := evalQuadDerivNum n (D_δ n) (T n * S n) (lowDegNonConstSubsets n d) Wsum
      (encodeGraphBits n G)
    let coinNum := (pNum * 2 ^ wCoin n) / (2 * (T n * S n))
    ((min (2 ^ wCoin n) coinNum : ℕ) : ℝ) / ((2 ^ wCoin n : ℕ) : ℝ)
  have ha0 (Wsum : List ℤ) (p : (Fin n → Bool) × GraphBits n) : 0 ≤ accG Wsum p.2 := by positivity
  have ha1 (Wsum : List ℤ) (p : (Fin n → Bool) × GraphBits n) : accG Wsum p.2 ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ wCoin n : ℕ) : ℝ))]
    exact_mod_cast min_le_left _ _
  let Ksup (S_tr : Fin (T n) → GraphBits n) : PMF ((Fin n → Bool) × GraphBits n) :=
    rejectFallbackPMF Q_approx (fun p ↦ accG (intFold S_tr).2 p.2)
      (ha0 (intFold S_tr).2) (ha1 (intFold S_tr).2) (K_rej n)
  let P_alg_sup : PMF ((Fin n → Bool) × GraphBits n) := (iidPMF (T n) P_approx).bind Ksup
  have hP_eval : ProbComp.eval (pptHardcoreWithSupport d qNum wP D_δ T S M_η wCoin K_rej n) =
      P_alg_sup.map (fun p ↦ (List.ofFn p.1, encodeGraphBits n p.2)) := by
    obtain ⟨hsgd_ev, _⟩ := eval_pptRunSGD_eq d qNum wP D_δ T S M_η n hD hT hS hM
    simp only [pptHardcoreWithSupport, ProbComp.eval_bind, P_alg_sup, PMF.map_bind]
    rw [hsgd_ev, PMF.bind_map]
    congr 1; funext S_tr
    exact eval_pptRejectWithSupport_eq d qNum wP D_δ T S wCoin K_rej n (intFold S_tr).2
  have hP_snd : ProbComp.eval (pptHardcoreSampler d qNum wP D_δ T S M_η wCoin K_rej n) =
      (P_alg_sup.map Prod.snd).map (encodeGraphBits n) := by
    rw [pptHardcoreSampler, ProbComp.eval_map, hP_eval, PMF.map_comp, PMF.map_comp]
    rfl
  -- Check that `Ksup S_tr`'s graph marginal equals `rejectFallbackPMF P_approx (accG ...)`.
  have hKsup_snd (S_tr : Fin (T n) → GraphBits n) :
      (Ksup S_tr).map Prod.snd =
        rejectFallbackPMF P_approx (accG (intFold S_tr).2)
          (fun G ↦ ha0 (intFold S_tr).2 (fun _ ↦ false, G))
          (fun G ↦ ha1 (intFold S_tr).2 (fun _ ↦ false, G)) (K_rej n) := by
    have hmean_eq : expectPMF Q_approx (fun p ↦ accG (intFold S_tr).2 p.2) =
        expectPMF P_approx (accG (intFold S_tr).2) := by
      rw [← hQ_snd, expectPMF_map]
    ext G
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun p _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero, Ksup, rejectFallbackPMF_toReal,
      hmean_eq]
    have hsum_Q : (∑ p : (Fin n → Bool) × GraphBits n,
        if G = p.2 then (Q_approx p).toReal else 0) = (P_approx G).toReal := by
      symm
      rw [← hQ_snd, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun p _ ↦ by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      refine sum_congr rfl fun p _ ↦ by split_ifs <;> simp
    rw [← hsum_Q, sum_mul]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs with h
    · subst h; rfl
    · simp
  -- Prove the bounds when `δ_eff ≤ ε₁`.
  have hmain (hδ_le : δ_eff ≤ ε₁) :
      relDensityLInf P_alg_sup Q_approx ≤
        (1 + 14 * c * ε₁) + 2 * errC + β * ((K_rej n : ℝ) + 1) ∧
      relDensityLInf (P_alg_sup.map Prod.snd) P_approx ≤
        (1 + 14 * c * ε₁) + 2 * errC + β * ((K_rej n : ℝ) + 1) ∧
      familyAdv (P_alg_sup.map Prod.snd) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
        δ_eff + 2 * q_tr * errC + β * q_tr := by
    obtain ⟨wHat, hwHatB, hwHatMin⟩ :=
      exists_dualObj_minimizer hsupp hc hδ_eff hV σ hhyp hadv4 hδ_le
    obtain ⟨_, hfold_spec⟩ := eval_pptRunSGD_eq d qNum wP D_δ T S M_η n hD hT hS hM
    let realStep := quantDualStep n d (D_δ n) (S n) (M_η n) hD
    have hsub (G : GraphBits n) (w u : EuclideanSpace ℝ (Fin hV.dim)) :
        dualLoss hV σ w G + ⟪dualGradSample hV σ w G, u - w⟫ ≤ dualLoss hV σ u G := by
      have h1 := σ.sub_ge_deriv_mul (1 + basisLinComb hV w G) (1 + basisLinComb hV u G)
      have hdiff : (1 + basisLinComb hV u G) - (1 + basisLinComb hV w G) =
          ∑ i : Fin hV.dim, (u.ofLp i - w.ofLp i) * hV.basis i.succ G := by
        rw [add_sub_add_left_eq_sub, basisLinComb_eq_sum, basisLinComb_eq_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
      have hinn : ⟪dualGradSample hV σ w G, u - w⟫ =
          σ.deriv (1 + basisLinComb hV w G) *
            ((1 + basisLinComb hV u G) - (1 + basisLinComb hV w G)) := by
        rw [hdiff, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [PiLp.sub_apply, dualGradSample_eq_toLp, WithLp.ofLp_toLp]; ring
      rw [hinn]; exact h1
    have hsqrt_dim : Real.sqrt (hV.dim : ℝ) ≤ q_tr := by
      have h1 : (hV.dim : ℝ) ≤ q_tr ^ 2 := hV.dim_le.trans (by nlinarith)
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
    have hquant (w : EuclideanSpace ℝ (Fin hV.dim)) (G : GraphBits n) :
        ‖(w - realStep w G) - (1 / (M_η n : ℝ)) • dualGradSample hV σ w G‖ ≤ q_tr / (S n : ℝ) :=
      (norm_quantDualStep_err_le hD hS hM w G).trans (div_le_div_of_nonneg_right hsqrt_dim hSR.le)
    set R : ℝ := q_tr ^ 3 / δ_eff
    set δ' : ℝ := δ_eff ^ 2 / (18 * R)
    have hR : 0 < R := by positivity
    have hδ' : 0 < δ' := by positivity
    let Ebad : Set (Fin (T n) → GraphBits n) :=
      {S_tr | δ' ≤ dualObj P_approx hV σ (quantSgdAvg realStep S_tr) - dualObj P_approx hV σ wHat}
    have hEbad_prob : ((iidPMF (T n) P_approx).toOuterMeasure Ebad).toReal ≤ β := by
      have hconv := quantized_sgd_convergence P_approx (η := 1 / (M_η n : ℝ)) (K := q_tr ^ 3)
        (εq := q_tr / (S n : ℝ)) (B := 4 * c + 1) (δ' := δ') (wHat := wHat)
        (by positivity) (by positivity) (by positivity) hδ'
        hsub (fun G w ↦ norm_dualGradSample_le hq_tr1 hV σ w G) hquant hwHatMin hwHatB hT
      exact hconv.trans hsgd_budget
    have h1V : (1 : GraphBits n → ℝ) ∈ lowDegreeGraphs n d := by
      rw [← hV.span_eq]; exact Submodule.subset_span ⟨0, hV.basis_zero⟩
    have hε₁_le : ε₁ ≤ 1 / (8 * c) :=
      (familyAdv_mono hsupp (by simpa [pointwisePow_eq_pow] using
        pointwisePow_mono_of_one_mem h1V (by decide : 1 ≤ 4))).trans hadv4
    have hcε₁ : c * ε₁ ≤ 1 / 8 := by
      have h1 := mul_le_mul_of_nonneg_left hε₁_le (by linarith : 0 ≤ c)
      have h2 : c * (1 / (8 * c)) = 1 / 8 := by field_simp [(by linarith : 0 < c).ne']
      linarith
    -- Analyze good trajectories `S_tr ∉ Ebad`.
    have hgood (S_tr : Fin (T n) → GraphBits n) (hS_tr : S_tr ∉ Ebad) :
        (∀ p, (Ksup S_tr p).toReal ≤ ((1 + 14 * c * ε₁) + 2 * errC) * (Q_approx p).toReal) ∧
        familyAdv ((Ksup S_tr).map Prod.snd) (erdosRenyi n)
          (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤ δ_eff + 2 * q_tr * errC := by
      set wBar := quantSgdAvg realStep S_tr
      have hobj : dualObj P_approx hV σ wBar ≤ dualObj P_approx hV σ wHat + δ' := by
        have hlt : dualObj P_approx hV σ wBar - dualObj P_approx hV σ wHat < δ' :=
          lt_of_not_ge hS_tr
        linarith
      have hlip : ∀ u v, ‖dualGrad P_approx hV σ u - dualGrad P_approx hV σ v‖ ≤ R * ‖u - v‖ :=
        fun u v ↦ by
          simpa [R, div_eq_inv_mul] using norm_dualGrad_sub_le (P :=
            P_approx) hq_tr1 (by positivity) hV σ u v
      have hgg := smooth_convex_grad_norm_sq_le hR (hasFDerivAt_dualObj hV σ) hlip hwHatMin wBar
      have hgrad : ‖dualGrad P_approx hV σ wBar‖ ≤ δ_eff / 3 := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have h1 : ‖dualGrad P_approx hV σ wBar‖ ^ 2 ≤ 2 * R * δ' := by
          rw [div_le_iff₀ (by positivity)] at hgg; nlinarith
        have h2 : 2 * R * δ' = (δ_eff / 3) ^ 2 := by
          simp only [δ']; field_simp [hR.ne']; ring
        linarith
      obtain ⟨hp0, hmean, hmean38, hdens_tilt, hadv_tilt⟩ :=
        hardcore_of_small_grad hsupp hc hδ_eff hV σ hhyp hadv4 hδ_le hgrad
      let pFn : GraphBits n → ℝ := fun G ↦ σ.deriv (1 + basisLinComb hV wBar G)
      have hp1 : ∀ G, pFn G ≤ 1 := fun G ↦ σ.deriv_le_one _
      obtain ⟨_, hW2_len, hwBar_eq⟩ := hfold_spec S_tr
      have hacc_close (G : GraphBits n) :
          accG (intFold S_tr).2 G ≤ pFn G ∧ |accG (intFold S_tr).2 G - pFn G| ≤
            1 / ((2 ^ wCoin n : ℕ) : ℝ) := by
        have hp_exact := evalQuadDerivNum_eq_quadSmooth_deriv n d (D_δ n) (T n * S n) hD
          (Nat.mul_pos hT hS) (intFold S_tr).2 hW2_len G
        rw [hwBar_eq] at hp_exact
        set pNum := evalQuadDerivNum n (D_δ n) (T n * S n) (lowDegNonConstSubsets n d)
          (intFold S_tr).2 (encodeGraphBits n G)
        set coinNum := (pNum * 2 ^ wCoin n) / (2 * (T n * S n))
        have hpNum_le : pNum ≤ 2 * (T n * S n) := evalQuadDerivNum_le _ _ _ _ _ _
        have hcoin_le : coinNum ≤ 2 ^ wCoin n :=
          Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hpNum_le)
        have hacc_val : accG (intFold S_tr).2 G = (coinNum : ℝ) / ((2 ^ wCoin n : ℕ) : ℝ) := by
          simp only [accG, pNum, coinNum, Nat.min_eq_right hcoin_le]
        have hden_pos : (0 : ℝ) < (2 * ((T n * S n : ℕ) : ℝ)) := by positivity
        have h2w_pos : (0 : ℝ) < ((2 ^ wCoin n : ℕ) : ℝ) := by positivity
        have hlo : (coinNum : ℝ) * (2 * ((T n * S n : ℕ) : ℝ)) ≤
            (pNum : ℝ) * ((2 ^ wCoin n : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (pNum * 2 ^ wCoin n) (2 * (T n * S n))
        have hhi : (pNum : ℝ) * ((2 ^ wCoin n : ℕ) : ℝ) <
            ((coinNum : ℝ) + 1) * (2 * ((T n * S n : ℕ) : ℝ)) := by
          have h1 : pNum * 2 ^ wCoin n < (coinNum + 1) * (2 * (T n * S n)) := by
            have hdm := Nat.div_add_mod (pNum * 2 ^ wCoin n) (2 * (T n * S n))
            have hml := Nat.mod_lt (pNum * 2 ^ wCoin n) (by positivity : 0 < 2 * (T n * S n))
            rw [Nat.add_mul, one_mul]
            change pNum * 2 ^ wCoin n < coinNum * (2 * (T n * S n)) + 2 * (T n * S n)
            have hdm' : coinNum * (2 * (T n * S n)) + (pNum * 2 ^ wCoin n) % (2 * (T n * S n)) =
                pNum * 2 ^ wCoin n := by rwa [mul_comm] at hdm
            omega
          exact_mod_cast h1
        have hpFn_eq : pFn G = (pNum : ℝ) / (2 * ((T n * S n : ℕ) : ℝ)) := hp_exact.symm
        have hle1 : accG (intFold S_tr).2 G ≤ pFn G := by
          rw [hacc_val, hpFn_eq, div_le_div_iff₀ h2w_pos hden_pos]
          exact hlo
        have hge1 : pFn G - 1 / ((2 ^ wCoin n : ℕ) : ℝ) ≤ accG (intFold S_tr).2 G := by
          rw [hacc_val, hpFn_eq]
          have h1 : (pNum : ℝ) / (2 * ((T n * S n : ℕ) : ℝ)) <
              ((coinNum : ℝ) + 1) / ((2 ^ wCoin n : ℕ) : ℝ) := by
            rw [div_lt_div_iff₀ hden_pos h2w_pos]; exact hhi
          have h2 : ((coinNum : ℝ) + 1) / ((2 ^ wCoin n : ℕ) : ℝ) =
              (coinNum : ℝ) / ((2 ^ wCoin n : ℕ) : ℝ) + 1 / ((2 ^ wCoin n : ℕ) : ℝ) := add_div _ _ _
          linarith
        refine ⟨hle1, ?_⟩
        rw [abs_le]; constructor <;> linarith
      set μ := expectPMF P_approx (accG (intFold S_tr).2)
      have hμ_eq_Q : expectPMF Q_approx (fun p ↦ accG (intFold S_tr).2 p.2) = μ := by
        dsimp only [μ]
        rw [← hQ_snd, expectPMF_map]
      have hμ_ge : expectPMF P_approx pFn - 1 / ((2 ^ wCoin n : ℕ) : ℝ) ≤ μ := by
        have hpt (G : GraphBits n) : pFn G - 1 / ((2 ^ wCoin n : ℕ) : ℝ) ≤
          accG (intFold S_tr).2 G := by
          have := (abs_le.mp (hacc_close G).2).1; linarith
        simpa [expectPMF_sub, expectPMF_const] using expectPMF_mono P_approx hpt
      have hμ_le_m : μ ≤ expectPMF P_approx pFn := expectPMF_mono P_approx fun G ↦ (hacc_close G).1
      have hμ14 : (1 : ℝ) / 4 ≤ μ := by linarith
      have hμ_pos : 0 < μ := by linarith
      have hμ1 : μ ≤ 1 := (expectPMF_mono P_approx fun G ↦ ha1 _ (fun _ ↦ false, G)).trans_eq
        (expectPMF_const _ 1)
      have hpow_le : (1 - μ) ^ K_rej n ≤ (3 / 4 : ℝ) ^ K_rej n :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      constructor
      · intro p
        dsimp only [Ksup]
        rw [rejectFallbackPMF_toReal, hμ_eq_Q]
        by_cases hQp0 : Q_approx p = 0
        · simp [hQp0]
        have hPpos : 0 < (P_approx p.2).toReal := by
          have hPne : P_approx p.2 ≠ 0 := by
            rw [← hQ_snd, ← PMF.mem_support_iff, PMF.mem_support_map_iff]
            exact ⟨p, (PMF.mem_support_iff _ _).mpr hQp0, rfl⟩
          exact ENNReal.toReal_pos hPne (P_approx.apply_ne_top _)
        have hpt_tilt : pFn p.2 / expectPMF P_approx pFn ≤ 1 + 14 * c * ε₁ := by
          have h1 := (abs_le_lInfNorm (relDensity (tiltPMF P_approx pFn hp0 hmean) P_approx)
            p.2).trans hdens_tilt
          rw [relDensity_eq_div, tiltPMF_toReal hp0 hmean, mul_div_cancel_left₀ _ hPpos.ne',
            abs_of_nonneg (div_nonneg (hp0 p.2) hmean.le)] at h1
          exact h1
        have hmean_pFn : 0 < expectPMF P_approx pFn := hmean
        have hgeo_le : geoSum μ (K_rej n) * accG (intFold S_tr).2 p.2 ≤
            (1 + 14 * c * ε₁) + 12 / ((2 ^ wCoin n : ℕ) : ℝ) := by
          have hgm : geoSum μ (K_rej n) ≤ 1 / μ := by
            rw [le_div_iff₀ hμ_pos, geoSum_mul]
            linarith [pow_nonneg (by linarith : 0 ≤ 1 - μ) (K_rej n)]
          have h1 : geoSum μ (K_rej n) * accG (intFold S_tr).2 p.2 ≤ pFn p.2 / μ := by
            calc geoSum μ (K_rej n) * accG (intFold S_tr).2 p.2
                ≤ (1 / μ) * pFn p.2 := mul_le_mul hgm (hacc_close p.2).1 (ha0 _ p) (by positivity)
              _ = pFn p.2 / μ := by ring
          have h2 : pFn p.2 / μ = (pFn p.2 / expectPMF P_approx pFn) *
              (1 + (expectPMF P_approx pFn - μ) / μ) := by
            field_simp [hμ_pos.ne', hmean_pFn.ne']; ring
          have h3 : (expectPMF P_approx pFn - μ) / μ ≤ 4 / ((2 ^ wCoin n : ℕ) : ℝ) := by
            have hdiff : expectPMF P_approx pFn - μ ≤ 1 / ((2 ^ wCoin n : ℕ) : ℝ) := by linarith
            calc (expectPMF P_approx pFn - μ) / μ
                ≤ (1 / ((2 ^ wCoin n : ℕ) : ℝ)) / (1 / 4) :=
                  div_le_div₀ (by positivity) hdiff (by norm_num) hμ14
              _ = 4 / ((2 ^ wCoin n : ℕ) : ℝ) := by ring
          have h4 : pFn p.2 / expectPMF P_approx pFn ≤ 3 := hpt_tilt.trans (by linarith)
          calc geoSum μ (K_rej n) * accG (intFold S_tr).2 p.2
              ≤ (pFn p.2 / expectPMF P_approx pFn) *
                  (1 + (expectPMF P_approx pFn - μ) / μ) := by rwa [h2] at h1
            _ = pFn p.2 / expectPMF P_approx pFn +
                  (pFn p.2 / expectPMF P_approx pFn) * ((expectPMF P_approx pFn - μ) / μ) := by ring
            _ ≤ (1 + 14 * c * ε₁) + 3 * (4 / ((2 ^ wCoin n : ℕ) : ℝ)) :=
                  add_le_add hpt_tilt
                    (mul_le_mul h4 h3 (div_nonneg (by linarith) hμ_pos.le) (by norm_num))
            _ = (1 + 14 * c * ε₁) + 12 / ((2 ^ wCoin n : ℕ) : ℝ) := by ring
        rw [mul_comm (Q_approx p).toReal]
        refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
        dsimp only [errC]
        have h12 : 12 / ((2 ^ wCoin n : ℕ) : ℝ) ≤ 2 * (8 / ((2 ^ wCoin n : ℕ) : ℝ)) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (K_rej n)]
      · rw [hKsup_snd]
        have hdist := dist_rejectFallbackPMF_tiltPMF_le P_approx pFn (accG (intFold S_tr).2)
          hp0 hp1 hmean (fun G ↦ ha0 _ (fun _ ↦ false, G)) (fun G ↦ ha1 _ (fun _ ↦ false, G))
          (by positivity) (fun G ↦ (hacc_close G).2) hμ_pos (K_rej n)
        have hdist_le : dist (rejectFallbackPMF P_approx (accG (intFold S_tr).2)
              (fun G ↦ ha0 _ (fun _ ↦ false, G)) (fun G ↦ ha1 _ (fun _ ↦ false, G)) (K_rej n))
            (tiltPMF P_approx pFn hp0 hmean) ≤ errC := by
          have hdiv : 1 / ((2 ^ wCoin n : ℕ) : ℝ) / expectPMF P_approx pFn ≤
              8 / ((2 ^ wCoin n : ℕ) : ℝ) := by
            calc 1 / ((2 ^ wCoin n : ℕ) : ℝ) / expectPMF P_approx pFn
                ≤ (1 / ((2 ^ wCoin n : ℕ) : ℝ)) / (3 / 8) :=
                  div_le_div₀ (by positivity) le_rfl (by norm_num) hmean38
              _ ≤ 8 / ((2 ^ wCoin n : ℕ) : ℝ) := by
                  have hpos : (0 : ℝ) < ((2 ^ wCoin n : ℕ) : ℝ) := by positivity
                  rw [div_div, div_le_div_iff₀ (by positivity) hpos]
                  linarith
          exact hdist.trans (add_le_add hpow_le hdiv)
        exact familyAdv_lowDeg_of_dist_le n d _ _ (by positivity) hdist_le hadv_tilt
    -- Combine good and bad trajectories for pointwise density & low-degree advantage.
    have hpt_sup (p : (Fin n → Bool) × GraphBits n) :
        (P_alg_sup p).toReal ≤
          ((1 + 14 * c * ε₁) + 2 * errC + β * ((K_rej n : ℝ) + 1)) * (Q_approx p).toReal := by
      dsimp only [P_alg_sup]
      rw [Cslib.Probability.PMF.bind_apply_toReal]
      have hpt (S_tr : Fin (T n) → GraphBits n) :
          (iidPMF (T n) P_approx S_tr).toReal * (Ksup S_tr p).toReal ≤
            (iidPMF (T n) P_approx S_tr).toReal *
              (((1 + 14 * c * ε₁) + 2 * errC) * (Q_approx p).toReal) +
            (if S_tr ∈ Ebad then (iidPMF (T n) P_approx S_tr).toReal else 0) *
              (((K_rej n : ℝ) + 1) * (Q_approx p).toReal) := by
        by_cases hb : S_tr ∈ Ebad
        · simp only [hb, ↓reduceIte]
          have h1 : (iidPMF (T n) P_approx S_tr).toReal * (Ksup S_tr p).toReal ≤
              (iidPMF (T n) P_approx S_tr).toReal *
                (((K_rej n : ℝ) + 1) * (Q_approx p).toReal) :=
            mul_le_mul_of_nonneg_left
              (rejectFallbackPMF_density_le_succ Q_approx _ _ _ (K_rej n) p) ENNReal.toReal_nonneg
          have hnn : 0 ≤ (iidPMF (T n) P_approx S_tr).toReal *
              (((1 + 14 * c * ε₁) + 2 * errC) * (Q_approx p).toReal) := by
            have hε₁_nn : 0 ≤ ε₁ := le_trans hδ_eff.le hδ_le
            have : 0 ≤ (1 + 14 * c * ε₁) + 2 * errC := by positivity
            exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg this ENNReal.toReal_nonneg)
          linarith
        · simp only [hb, ↓reduceIte, zero_mul, add_zero]
          exact mul_le_mul_of_nonneg_left ((hgood S_tr hb).1 p) ENNReal.toReal_nonneg
      calc ∑ S_tr, (iidPMF (T n) P_approx S_tr).toReal * (Ksup S_tr p).toReal
          ≤ ∑ S_tr, ((iidPMF (T n) P_approx S_tr).toReal *
              (((1 + 14 * c * ε₁) + 2 * errC) * (Q_approx p).toReal) +
            (if S_tr ∈ Ebad then (iidPMF (T n) P_approx S_tr).toReal else 0) *
              (((K_rej n : ℝ) + 1) * (Q_approx p).toReal)) := sum_le_sum fun S_tr _ ↦ hpt S_tr
        _ = ((1 + 14 * c * ε₁) + 2 * errC) * (Q_approx p).toReal +
            ((iidPMF (T n) P_approx).toOuterMeasure Ebad).toReal *
              (((K_rej n : ℝ) + 1) * (Q_approx p).toReal) := by
            rw [sum_add_distrib, ← sum_mul, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
            congr 2
            rw [← expectPMF_indicator_one, expectPMF_eq_sum]
            exact sum_congr rfl fun S_tr _ ↦ by by_cases h : S_tr ∈ Ebad <;> simp [h]
        _ ≤ ((1 + 14 * c * ε₁) + 2 * errC) * (Q_approx p).toReal +
              β * (((K_rej n : ℝ) + 1) * (Q_approx p).toReal) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hEbad_prob
              (mul_nonneg (by positivity) ENNReal.toReal_nonneg))
        _ = ((1 + 14 * c * ε₁) + 2 * errC + β * ((K_rej n : ℝ) + 1)) * (Q_approx p).toReal := by
            ring
    have hC_nn : 0 ≤ (1 + 14 * c * ε₁) + 2 * errC + β * ((K_rej n : ℝ) + 1) := by
      have hε₁_nn : 0 ≤ ε₁ := le_trans hδ_eff.le hδ_le
      positivity
    have hdens_sup : relDensityLInf P_alg_sup Q_approx ≤
        (1 + 14 * c * ε₁) + 2 * errC + β * ((K_rej n : ℝ) + 1) :=
      relDensityLInf_le_of_forall hC_nn hpt_sup
    have hdens_snd : relDensityLInf (P_alg_sup.map Prod.snd) P_approx ≤
        (1 + 14 * c * ε₁) + 2 * errC + β * ((K_rej n : ℝ) + 1) := by
      rw [← hQ_snd]
      exact relDensityLInf_map_snd_le P_alg_sup Q_approx hC_nn hpt_sup
    have hadv_snd : familyAdv (P_alg_sup.map Prod.snd) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤ δ_eff + 2 * q_tr * errC + β * q_tr := by
      have hbind_eq : P_alg_sup.map Prod.snd =
          (iidPMF (T n) P_approx).bind fun S_tr ↦ (Ksup S_tr).map Prod.snd := by
        simp [P_alg_sup, PMF.map_bind]
      rw [hbind_eq]
      refine (familyAdv_bind_le hV (iidPMF (T n) P_approx) _).trans ?_
      have hpt (S_tr : Fin (T n) → GraphBits n) :
          familyAdv ((Ksup S_tr).map Prod.snd) (erdosRenyi n)
              (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
            (δ_eff + 2 * q_tr * errC) + if S_tr ∈ Ebad then q_tr else 0 := by
        by_cases hb : S_tr ∈ Ebad
        · simp only [hb, ↓reduceIte]
          have : 0 ≤ δ_eff + 2 * q_tr * errC := by positivity
          linarith [familyAdv_lowDeg_le_q n d ((Ksup S_tr).map Prod.snd)]
        · simp only [hb, ↓reduceIte, add_zero]
          exact (hgood S_tr hb).2
      have hm := expectPMF_mono (iidPMF (T n) P_approx) hpt
      rw [expectPMF_add, expectPMF_const] at hm
      have hind : expectPMF (iidPMF (T n) P_approx) (fun S_tr ↦ if S_tr ∈ Ebad then q_tr else 0) =
          q_tr * ((iidPMF (T n) P_approx).toOuterMeasure Ebad).toReal := by
        rw [← expectPMF_indicator_one, ← expectPMF_const_mul]
        congr 1; funext S_tr; split_ifs <;> ring
      rw [hind] at hm
      have hq_nn : 0 ≤ q_tr := by positivity
      exact hm.trans (add_le_add le_rfl
        (by rw [mul_comm β q_tr]; exact mul_le_mul_of_nonneg_left hEbad_prob hq_nn))
    exact ⟨hdens_sup, hdens_snd, hadv_snd⟩
  refine ⟨P_alg_sup, hP_eval, hP_snd, ?_, hmain⟩
  intro p
  by_cases htriv : ε₁ ≤ δ_eff
  · simp only [htriv, ↓reduceIte, P_alg_sup, Cslib.Probability.PMF.bind_apply_toReal]
    calc ∑ S_tr : Fin (T n) → GraphBits n, (iidPMF (T n) P_approx S_tr).toReal *
          (Ksup S_tr p).toReal
        ≤ ∑ S_tr : Fin (T n) → GraphBits n, (iidPMF (T n) P_approx S_tr).toReal *
            (((K_rej n : ℝ) + 1) * (Q_approx p).toReal) :=
          sum_le_sum fun S_tr _ ↦ mul_le_mul_of_nonneg_left
            (rejectFallbackPMF_density_le_succ Q_approx _ _ _ _ p) ENNReal.toReal_nonneg
      _ = ((K_rej n : ℝ) + 1) * (Q_approx p).toReal := by
          rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  · simp only [htriv, ↓reduceIte]
    have hdens := (hmain (le_of_not_ge htriv)).1
    by_cases hQ0 : Q_approx p = 0
    · have hP0 : P_alg_sup p = 0 := by
        dsimp only [P_alg_sup]
        rw [PMF.bind_apply]
        refine tsum_eq_zero_iff.mpr fun S_tr ↦ ?_
        have hK0 : Ksup S_tr p = 0 := by
          refine (ENNReal.toReal_eq_zero_iff _).mp ?_ |>.resolve_right (PMF.apply_ne_top _ _)
          have h1 := rejectFallbackPMF_density_le_succ Q_approx
            (fun p ↦ accG (intFold S_tr).2 p.2) (ha0 _) (ha1 _) (K_rej n) p
          rw [hQ0, ENNReal.toReal_zero, mul_zero] at h1
          exact le_antisymm h1 ENNReal.toReal_nonneg
        rw [hK0, mul_zero]
      simp [hP0, hQ0]
    · have hQpos : 0 < (Q_approx p).toReal := ENNReal.toReal_pos hQ0 (Q_approx.apply_ne_top p)
      have hrat := (abs_le_lInfNorm (relDensity P_alg_sup Q_approx) p).trans hdens
      rw [relDensity_eq_div, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hQpos.le)] at hrat
      exact (div_le_iff₀ hQpos).mp hrat

end RejectionAndHardcore

end Papers.arxiv_2505_01990
