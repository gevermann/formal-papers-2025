module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Giblin, Alexander Wettig, "Envelopes
   of lines, unfoldings and breaking symmetry", arXiv:2506.16547,
   https://arxiv.org/abs/2506.16547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2506_16547.OneCircleHalfAngleRoots
public import Papers.arxiv_2506_16547.OneCircleSelfCrossings

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Self-Crossing Count for One-Circle Envelopes (`OneCircleSelfCrossingCount`)

Completes Theorem 2.1(iii) (`\label{th}(iii)`) of Giblin and Wettig (`arXiv:2506.16547`) by
proving that for every rational $m = a/b \notin \{-1, 0, 1\}$ in lowest terms with $b > 0$, the
number of self-crossing points in $\mathbb{R}^2$ of the one-circle envelope on $[0, 2b\pi)$ equals
$(|a| - 1)|a - b|$ when $|m| < 1$ and $(b - 1)|a - b|$ when $|m| > 1$, and instantiates the
center/right diagram of Figure 1 (`\label{fig:exs1}`, $m = 5/4$, which has $1$ simple cusp and
$3$ self-crossings on the horizontal axis of symmetry).

## Main declarations

* `Papers.arxiv_2506_16547.oneCircleSelfCrossingSet_ncard`: exact cardinality in $\mathbb{R}^2$
  of the self-crossing locus for any rational $m = a/b \notin \{-1, 0, 1\}$ in lowest terms with
  $b > 0$ (Theorem 2.1(iii)).
* `Papers.arxiv_2506_16547.figure1_m5over4_cusps_and_crossings`: instantiation for Figure 1
  (center/right, $m = 5/4$), showing $1$ simple cusp, $3$ self-crossings, and that all $3$
  self-crossings lie on the horizontal axis of symmetry $y = 0$.

## Source correspondence

* `Wettig-Giblin.tex` (`arXiv:2506.16547`):
  * Theorem `\label{th}`(iii): `oneCircleSelfCrossingSet_ncard`.
  * Figure `\label{fig:exs1}` ($m = 5/4$): `figure1_m5over4_cusps_and_crossings`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2506_16547

public section

/-! ### 1. Periodicity, modular reduction to `[0, 2bπ)`, and trigonometric helpers -/

private lemma abs_sin_abs (x : ℝ) : |Real.sin (|x|)| = |Real.sin x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.sin_neg, abs_neg]

private lemma cos_eq_neg_one_iff_int (θ : ℝ) :
    (Real.cos θ = -1) ↔ ∃ k : ℤ, ((2 * k + 1 : ℤ) : ℝ) * Real.pi = θ := by
  have h : (Real.cos θ = -1) ↔ Real.cos (θ - Real.pi) = 1 := by
    rw [Real.cos_sub_pi]; constructor <;> intro h <;> linarith
  rw [h, Real.cos_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; push_cast at hk ⊢; linarith
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; push_cast at hk ⊢; linarith

private lemma oneCircleEnvelope_periodic_nat (a : ℤ) {b : ℕ} (hb : 0 < b) (t : ℝ) (n : ℕ) :
    oneCircleEnvelope ((a : ℝ) / b) (t + (n : ℝ) * (2 * b * Real.pi)) =
      oneCircleEnvelope ((a : ℝ) / b) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : t + ((n + 1 : ℕ) : ℝ) * (2 * b * Real.pi) =
        (t + (n : ℝ) * (2 * b * Real.pi)) + 2 * b * Real.pi := by push_cast; ring
    rw [h1, oneCircleEnvelope_periodic a hb, ih]

private lemma oneCircleEnvelope_periodic_int (a : ℤ) {b : ℕ} (hb : 0 < b) (t : ℝ) (k : ℤ) :
    oneCircleEnvelope ((a : ℝ) / b) (t + (k : ℝ) * (2 * b * Real.pi)) =
      oneCircleEnvelope ((a : ℝ) / b) t := by
  cases k with
  | ofNat n =>
    simpa using oneCircleEnvelope_periodic_nat a hb t n
  | negSucc n =>
    have h1 : t = (t + (Int.negSucc n : ℝ) * (2 * b * Real.pi)) +
        ((n + 1 : ℕ) : ℝ) * (2 * b * Real.pi) := by
      rw [Int.cast_negSucc]
      push_cast
      ring
    conv_rhs => rw [h1]
    rw [oneCircleEnvelope_periodic_nat a hb]

private noncomputable def wrapPeriod (b : ℕ) (t : ℝ) : ℝ :=
  t - (⌊t / (2 * (b : ℝ) * Real.pi)⌋ : ℝ) * (2 * (b : ℝ) * Real.pi)

private lemma wrapPeriod_mem_Ico {b : ℕ} (hb : 0 < b) (t : ℝ) :
    wrapPeriod b t ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hP_pos : 0 < 2 * (b : ℝ) * Real.pi := by positivity [Real.pi_pos]
  unfold wrapPeriod
  constructor
  · have hle := Int.floor_le (t / (2 * (b : ℝ) * Real.pi))
    have := (le_div_iff₀ hP_pos).mp hle
    linarith
  · have hlt := Int.lt_floor_add_one (t / (2 * (b : ℝ) * Real.pi))
    have := (div_lt_iff₀ hP_pos).mp hlt
    linarith

private lemma oneCircleEnvelope_wrapPeriod (a : ℤ) {b : ℕ} (hb : 0 < b) (t : ℝ) :
    oneCircleEnvelope ((a : ℝ) / b) (wrapPeriod b t) = oneCircleEnvelope ((a : ℝ) / b) t := by
  unfold wrapPeriod
  have h1 : t = (t - (⌊t / (2 * (b : ℝ) * Real.pi)⌋ : ℝ) * (2 * (b : ℝ) * Real.pi)) +
      (⌊t / (2 * (b : ℝ) * Real.pi)⌋ : ℝ) * (2 * b * Real.pi) := by ring
  conv_rhs => rw [h1]
  rw [oneCircleEnvelope_periodic_int a hb]

private lemma wrapPeriod_eq_iff {b : ℕ} (hb : 0 < b) (t₁ t₂ : ℝ) :
    wrapPeriod b t₁ = wrapPeriod b t₂ ↔
      ∃ k : ℤ, t₁ - t₂ = (k : ℝ) * (2 * (b : ℝ) * Real.pi) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hP_pos : 0 < 2 * (b : ℝ) * Real.pi := by positivity [Real.pi_pos]
  set P := 2 * (b : ℝ) * Real.pi
  constructor
  · intro heq
    refine ⟨⌊t₁ / P⌋ - ⌊t₂ / P⌋, ?_⟩
    unfold wrapPeriod at heq
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    have hm1 := wrapPeriod_mem_Ico hb t₁
    have hm2 := wrapPeriod_mem_Ico hb t₂
    have hdiff : wrapPeriod b t₁ - wrapPeriod b t₂ =
        ((k - (⌊t₁ / P⌋ - ⌊t₂ / P⌋) : ℤ) : ℝ) * P := by
      unfold wrapPeriod
      push_cast
      linarith
    set d : ℤ := k - (⌊t₁ / P⌋ - ⌊t₂ / P⌋)
    have hd_lt : (d : ℝ) < 1 := by
      have : (d : ℝ) * P < 1 * P := by linarith [hm1.2, hm2.1]
      exact lt_of_mul_lt_mul_right this (le_of_lt hP_pos)
    have hd_gt : (-1 : ℝ) < (d : ℝ) := by
      have : (-1 : ℝ) * P < (d : ℝ) * P := by linarith [hm1.1, hm2.2]
      exact lt_of_mul_lt_mul_right this (le_of_lt hP_pos)
    have hd0 : d = 0 := by
      have hd1 : d < 1 := Int.cast_lt.mp (by simpa using hd_lt)
      have hd2 : -1 < d := Int.cast_lt.mp (by simpa using hd_gt)
      omega
    rw [hd0, Int.cast_zero, zero_mul] at hdiff
    linarith

private lemma oneCircleEnvelope_eq_of_midpoint_general {m α δ : ℝ} (hmn1 : m + 1 ≠ 0)
    (h : (Real.sin (m * δ) = m * Real.sin δ ∧ Real.cos ((m - 1) * α) = -1) ∨
         (Real.sin (m * δ) = -m * Real.sin δ ∧ Real.cos ((m - 1) * α) = 1)) :
    oneCircleEnvelope m (α + δ) = oneCircleEnvelope m (α - δ) := by
  have hmα : m * α = (m * (α + δ) + m * (α - δ)) / 2 := by ring
  have hmδ : m * δ = (m * (α + δ) - m * (α - δ)) / 2 := by ring
  have hcos_sub : Real.cos ((m - 1) * α) =
      Real.cos (m * α) * Real.cos α + Real.sin (m * α) * Real.sin α := by
    have : (m - 1) * α = m * α - α := by ring
    rw [this, Real.cos_sub]
  have hcos_prod : ∀ u v : ℝ, Real.cos u - Real.cos v =
      -2 * Real.sin ((u + v) / 2) * Real.sin ((u - v) / 2) := by
    intro u v
    have h1 : u = (u + v) / 2 + (u - v) / 2 := by ring
    have h2 : v = (u + v) / 2 - (u - v) / 2 := by ring
    conv_lhs => rw [h1, h2]
    rw [Real.cos_add, Real.cos_sub]; ring_nf
  have hsin_prod : ∀ u v : ℝ, Real.sin u - Real.sin v =
      2 * Real.cos ((u + v) / 2) * Real.sin ((u - v) / 2) := by
    intro u v
    have h1 : u = (u + v) / 2 + (u - v) / 2 := by ring
    have h2 : v = (u + v) / 2 - (u - v) / 2 := by ring
    conv_lhs => rw [h1, h2]
    rw [Real.sin_add, Real.sin_sub]; ring_nf
  rcases h with ⟨hpos, hcos1⟩ | ⟨hneg, hcos1⟩
  · have hsin_sum : Real.sin α + Real.sin (m * α) = 0 := by
      have hs1 := Real.sin_sq_add_cos_sq α
      have hs2 := Real.sin_sq_add_cos_sq (m * α)
      rw [hcos_sub] at hcos1
      have hsq : (Real.sin α + Real.sin (m * α)) ^ 2 + (Real.cos α + Real.cos (m * α)) ^ 2 = 0 := by
        linear_combination hs1 + hs2 + 2 * hcos1
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.cos α + Real.cos (m * α))])
    have hcos_sum : Real.cos α + Real.cos (m * α) = 0 := by
      have hs1 := Real.sin_sq_add_cos_sq α
      have hs2 := Real.sin_sq_add_cos_sq (m * α)
      rw [hcos_sub] at hcos1
      have hsq : (Real.sin α + Real.sin (m * α)) ^ 2 + (Real.cos α + Real.cos (m * α)) ^ 2 = 0 := by
        linear_combination hs1 + hs2 + 2 * hcos1
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sin α + Real.sin (m * α))])
    ext
    · simp only [oneCircleEnvelope_apply, oneCircleEnvelopeX_apply]
      rw [div_eq_div_iff hmn1 hmn1]
      have hx' : m * (Real.cos (α + δ) - Real.cos (α - δ)) +
          (Real.cos (m * (α + δ)) - Real.cos (m * (α - δ))) = 0 := by
        rw [hcos_prod, hcos_prod (m * (α + δ)),
          show (α + δ + (α - δ)) / 2 = α by ring, show (α + δ - (α - δ)) / 2 = δ by ring,
          ← hmα, ← hmδ, hpos]
        linear_combination -2 * m * Real.sin δ * hsin_sum
      linear_combination (m + 1) * hx'
    · simp only [oneCircleEnvelope_apply, oneCircleEnvelopeY_apply]
      rw [div_eq_div_iff hmn1 hmn1]
      have hy' : m * (Real.sin (α + δ) - Real.sin (α - δ)) +
          (Real.sin (m * (α + δ)) - Real.sin (m * (α - δ))) = 0 := by
        rw [hsin_prod, hsin_prod (m * (α + δ)),
          show (α + δ + (α - δ)) / 2 = α by ring, show (α + δ - (α - δ)) / 2 = δ by ring,
          ← hmα, ← hmδ, hpos]
        linear_combination 2 * m * Real.sin δ * hcos_sum
      linear_combination (m + 1) * hy'
  · have hsin_diff : Real.sin α - Real.sin (m * α) = 0 := by
      have hs1 := Real.sin_sq_add_cos_sq α
      have hs2 := Real.sin_sq_add_cos_sq (m * α)
      rw [hcos_sub] at hcos1
      have hsq : (Real.sin α - Real.sin (m * α)) ^ 2 + (Real.cos α - Real.cos (m * α)) ^ 2 = 0 := by
        linear_combination hs1 + hs2 - 2 * hcos1
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.cos α - Real.cos (m * α))])
    have hcos_diff : Real.cos α - Real.cos (m * α) = 0 := by
      have hs1 := Real.sin_sq_add_cos_sq α
      have hs2 := Real.sin_sq_add_cos_sq (m * α)
      rw [hcos_sub] at hcos1
      have hsq : (Real.sin α - Real.sin (m * α)) ^ 2 + (Real.cos α - Real.cos (m * α)) ^ 2 = 0 := by
        linear_combination hs1 + hs2 - 2 * hcos1
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sin α - Real.sin (m * α))])
    ext
    · simp only [oneCircleEnvelope_apply, oneCircleEnvelopeX_apply]
      rw [div_eq_div_iff hmn1 hmn1]
      have hx' : m * (Real.cos (α + δ) - Real.cos (α - δ)) +
          (Real.cos (m * (α + δ)) - Real.cos (m * (α - δ))) = 0 := by
        rw [hcos_prod, hcos_prod (m * (α + δ)),
          show (α + δ + (α - δ)) / 2 = α by ring, show (α + δ - (α - δ)) / 2 = δ by ring,
          ← hmα, ← hmδ, hneg]
        linear_combination -2 * m * Real.sin δ * hsin_diff
      linear_combination (m + 1) * hx'
    · simp only [oneCircleEnvelope_apply, oneCircleEnvelopeY_apply]
      rw [div_eq_div_iff hmn1 hmn1]
      have hy' : m * (Real.sin (α + δ) - Real.sin (α - δ)) +
          (Real.sin (m * (α + δ)) - Real.sin (m * (α - δ))) = 0 := by
        rw [hsin_prod, hsin_prod (m * (α + δ)),
          show (α + δ + (α - δ)) / 2 = α by ring, show (α + δ - (α - δ)) / 2 = δ by ring,
          ← hmα, ← hmδ, hneg]
        linear_combination 2 * m * Real.sin δ * hcos_diff
      linear_combination (m + 1) * hy'

/-! ### 2. Boundary cases `b = 1` and `|a| = 1` -/

private lemma oneCircleSelfCrossingSet_ncard_of_denom_one {a : ℤ}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (haneg : a ≠ -1) :
    {w : ℝ × ℝ | ∃ t₁ ∈ Set.Ico (0 : ℝ) (2 * ((1 : ℕ) : ℝ) * Real.pi),
      ∃ t₂ ∈ Set.Ico (0 : ℝ) (2 * ((1 : ℕ) : ℝ) * Real.pi),
        t₁ ≠ t₂ ∧ oneCircleEnvelope ((a : ℝ) / (1 : ℕ)) t₁ = w ∧
          oneCircleEnvelope ((a : ℝ) / (1 : ℕ)) t₂ = w}.ncard =
      oneCircleSelfCrossingCount a 1 := by
  have heq : {w : ℝ × ℝ | ∃ t₁ ∈ Set.Ico (0 : ℝ) (2 * ((1 : ℕ) : ℝ) * Real.pi),
      ∃ t₂ ∈ Set.Ico (0 : ℝ) (2 * ((1 : ℕ) : ℝ) * Real.pi),
        t₁ ≠ t₂ ∧ oneCircleEnvelope ((a : ℝ) / (1 : ℕ)) t₁ = w ∧
          oneCircleEnvelope ((a : ℝ) / (1 : ℕ)) t₂ = w} =
      {w : ℝ × ℝ | ∃ t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        ∃ t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
          t₁ ≠ t₂ ∧ oneCircleEnvelope (a : ℝ) t₁ = w ∧ oneCircleEnvelope (a : ℝ) t₂ = w} := by
    ext w; simp
  rw [heq, oneCircleEnvelope_no_selfCrossing_of_denom_one ha0 ha1 haneg, Set.ncard_empty,
    oneCircleSelfCrossingCount_def]
  have ha_ge1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha0
  have hnot : ¬ a.natAbs < 1 := not_lt.mpr ha_ge1
  simp [hnot]

private lemma oneCircleSelfCrossingSet_ncard_of_num_abs_one {a : ℤ} {b : ℕ} (hb2 : 2 ≤ b)
    (ha1 : a.natAbs = 1) :
    {w : ℝ × ℝ | ∃ t₁ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
      ∃ t₂ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
        t₁ ≠ t₂ ∧ oneCircleEnvelope ((a : ℝ) / b) t₁ = w ∧
          oneCircleEnvelope ((a : ℝ) / b) t₂ = w}.ncard =
      oneCircleSelfCrossingCount a b := by
  have hb : 0 < b := lt_of_lt_of_le Nat.zero_lt_two hb2
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have ha0 : a ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hcop : Nat.Coprime a.natAbs b := by rw [ha1]; exact Nat.coprime_one_left b
  have ha_ne_negb : a ≠ -(b : ℤ) := by omega
  have hcount0 : oneCircleSelfCrossingCount a b = 0 := by
    rw [oneCircleSelfCrossingCount_def]
    split_ifs
    · simp [ha1]
    · omega
  rw [hcount0]
  have hemp : {w : ℝ × ℝ | ∃ t₁ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
      ∃ t₂ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
        t₁ ≠ t₂ ∧ oneCircleEnvelope ((a : ℝ) / b) t₁ = w ∧
          oneCircleEnvelope ((a : ℝ) / b) t₂ = w} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro t₁ ht₁ t₂ ht₂ hne hw1 hw2
    obtain ⟨_, hcases⟩ := (oneCircleEnvelope_eq_iff_midpoint hb hcop ha0 ha_ne_negb
      ht₁ ht₂ hne).mp (hw1.trans hw2.symm)
    set θ : ℝ := |t₁ - t₂| / (2 * (b : ℝ))
    have hdiff_pos : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hdiff_lt : |t₁ - t₂| < 2 * (b : ℝ) * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    have hθ_pos : 0 < θ := div_pos hdiff_pos (by positivity)
    have hθ_lt : θ < Real.pi := by
      dsimp [θ]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hbθ : (b : ℝ) * θ = |(t₁ - t₂) / 2| := by
      dsimp [θ]; rw [abs_div, abs_two]; field_simp [hb0]
    have ha_cases : a = 1 ∨ a = -1 := by
      rcases le_total 0 a with h0 | h0
      · left; omega
      · right; omega
    have hsin_a : |Real.sin (((a : ℝ) / b) * ((t₁ - t₂) / 2))| = Real.sin θ := by
      rcases ha_cases with rfl | rfl
      · have harg : ((1 : ℤ) : ℝ) / b * ((t₁ - t₂) / 2) = (t₁ - t₂) / (2 * (b : ℝ)) := by
          push_cast; ring
        rw [harg, ← abs_sin_abs, show |(t₁ - t₂) / (2 * (b : ℝ))| = θ by
          dsimp [θ]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * b)],
          abs_of_pos hsinθ_pos]
      · have harg : ((-1 : ℤ) : ℝ) / b * ((t₁ - t₂) / 2) = -((t₁ - t₂) / (2 * (b : ℝ))) := by
          push_cast; ring
        rw [harg, Real.sin_neg, abs_neg, ← abs_sin_abs,
          show |(t₁ - t₂) / (2 * (b : ℝ))| = θ by
            dsimp [θ]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * b)],
          abs_of_pos hsinθ_pos]
    have hsin_b : |Real.sin ((t₁ - t₂) / 2)| = |Real.sin ((b : ℝ) * θ)| := by
      rw [hbθ, abs_sin_abs]
    have habs_rel : |Real.sin (((a : ℝ) / b) * ((t₁ - t₂) / 2))| =
        (1 / (b : ℝ)) * |Real.sin ((t₁ - t₂) / 2)| := by
      rcases hcases with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · rw [hpos, abs_mul, abs_div, abs_of_pos hb_pos]
        have : |(a : ℝ)| = 1 := by rcases ha_cases with rfl | rfl <;> norm_num
        rw [this]
      · rw [hneg, abs_mul, abs_neg, abs_div, abs_of_pos hb_pos]
        have : |(a : ℝ)| = 1 := by rcases ha_cases with rfl | rfl <;> norm_num
        rw [this]
    rw [hsin_a, hsin_b] at habs_rel
    have hmul : (b : ℝ) * Real.sin θ = |Real.sin ((b : ℝ) * θ)| := by
      have := congrArg (fun x ↦ (b : ℝ) * x) habs_rel
      field_simp [hb0] at this
      linarith
    have hcos_lt : |Real.cos θ| < 1 := by
      have hsq := Real.cos_sq_add_sin_sq θ
      have : Real.cos θ ^ 2 < 1 := by nlinarith
      have : |Real.cos θ| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using this
      nlinarith [abs_nonneg (Real.cos θ)]
    have hlt_b : ∀ n : ℕ, 2 ≤ n → |Real.sin ((n : ℝ) * θ)| < (n : ℝ) * Real.sin θ := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [Nat.cast_ofNat, Real.sin_two_mul, abs_mul, abs_mul, abs_two, abs_of_pos hsinθ_pos]
        nlinarith
      | succ k hk ih =>
        have hadd : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
        rw [hadd, Real.sin_add]
        have htri := abs_add_le (Real.sin ((k : ℝ) * θ) * Real.cos θ)
          (Real.cos ((k : ℝ) * θ) * Real.sin θ)
        rw [abs_mul, abs_mul, abs_of_pos hsinθ_pos] at htri
        have h1 : |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| ≤ |Real.sin ((k : ℝ) * θ)| * 1 :=
          mul_le_mul_of_nonneg_left (le_of_lt hcos_lt) (abs_nonneg _)
        have h2 : |Real.cos ((k : ℝ) * θ)| * Real.sin θ ≤ 1 * Real.sin θ :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (le_of_lt hsinθ_pos)
        push_cast; linarith
    linarith [hlt_b b hb2]
  rw [hemp, Set.ncard_empty]

/-! ### 3. Bijection helpers for `2 ≤ |a|` and `2 ≤ b` -/

private def halfAngleSet (p q : ℕ) : Set ℝ :=
  {θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) |
    (q : ℝ) * |Real.sin ((p : ℝ) * θ)| = (p : ℝ) * |Real.sin ((q : ℝ) * θ)| ∧
      Real.sin ((p : ℝ) * θ) ≠ 0}

private def crossingSet (a : ℤ) (b : ℕ) : Set (ℝ × ℝ) :=
  {w : ℝ × ℝ |
    ∃ t₁ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
      ∃ t₂ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
        t₁ ≠ t₂ ∧ oneCircleEnvelope ((a : ℝ) / b) t₁ = w ∧
          oneCircleEnvelope ((a : ℝ) / b) t₂ = w}

private lemma halfAngleSet_symm {a : ℤ} {b : ℕ} (hb : 0 < b) (ha0 : a ≠ 0) (θ : ℝ) :
    (((max a.natAbs b : ℕ) : ℝ) * |Real.sin (((min a.natAbs b : ℕ) : ℝ) * θ)| =
        ((min a.natAbs b : ℕ) : ℝ) * |Real.sin (((max a.natAbs b : ℕ) : ℝ) * θ)| ∧
      Real.sin (((min a.natAbs b : ℕ) : ℝ) * θ) ≠ 0) ↔
    ((b : ℝ) * |Real.sin ((a : ℝ) * θ)| = (a.natAbs : ℝ) * |Real.sin ((b : ℝ) * θ)| ∧
      Real.sin ((b : ℝ) * θ) ≠ 0) := by
  have ha_pos : (0 : ℝ) < a.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha0)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsin_a : |Real.sin ((a : ℝ) * θ)| = |Real.sin ((a.natAbs : ℝ) * θ)| := by
    rcases le_total 0 a with h0 | h0
    · have : (a.natAbs : ℤ) = a := Int.ofNat_natAbs_of_nonneg h0
      rw [← Int.cast_natCast, this]
    · have : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos h0
      rw [← Int.cast_natCast, this, Int.cast_neg, neg_mul, Real.sin_neg, abs_neg]
  rw [hsin_a]
  rcases le_total a.natAbs b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rintro ⟨heq, hne⟩
      refine ⟨heq, ?_⟩
      intro hb0'
      rw [hb0', abs_zero, mul_zero] at heq
      have : |Real.sin ((a.natAbs : ℝ) * θ)| = 0 := by nlinarith
      exact hne (abs_eq_zero.mp this)
    · rintro ⟨heq, hne⟩
      refine ⟨heq, ?_⟩
      intro ha0'
      rw [ha0', abs_zero, mul_zero] at heq
      have : |Real.sin ((b : ℝ) * θ)| = 0 := by nlinarith
      exact hne (abs_eq_zero.mp this)
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩

private noncomputable def crossingSgn (a : ℤ) (b : ℕ) (θ : ℝ) : ℝ :=
  if Real.sin ((a : ℝ) * θ) = ((a : ℝ) / b) * Real.sin ((b : ℝ) * θ) then 1 else -1

private lemma crossingSgn_spec {a : ℤ} {b : ℕ} (hb : 0 < b) (ha0 : a ≠ 0) {θ : ℝ}
    (hθ : θ ∈ halfAngleSet (min a.natAbs b) (max a.natAbs b)) :
    (crossingSgn a b θ = 1 ∨ crossingSgn a b θ = -1) ∧
    Real.sin ((a : ℝ) * θ) = crossingSgn a b θ * ((a : ℝ) / b) * Real.sin ((b : ℝ) * θ) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  obtain ⟨heq, _⟩ := (halfAngleSet_symm hb ha0 θ).mp hθ.2
  have habs_div : |Real.sin ((a : ℝ) * θ)| = |((a : ℝ) / b) * Real.sin ((b : ℝ) * θ)| := by
    rw [abs_mul, abs_div, abs_of_pos hb_pos]
    have ha_cast : |(a : ℝ)| = (a.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [ha_cast]
    have := congrArg (fun x ↦ x / (b : ℝ)) heq
    field_simp [hb0] at this ⊢
    linarith
  rcases abs_eq_abs.mp habs_div with hpos | hneg
  · refine ⟨Or.inl (by simp only [crossingSgn, hpos, ↓reduceIte]), ?_⟩
    simp only [crossingSgn, hpos, ↓reduceIte]; ring
  · by_cases hpos : Real.sin ((a : ℝ) * θ) = ((a : ℝ) / b) * Real.sin ((b : ℝ) * θ)
    · refine ⟨Or.inl (by simp only [crossingSgn, hpos, ↓reduceIte]), ?_⟩
      simp only [crossingSgn, hpos, ↓reduceIte]; ring
    · refine ⟨Or.inr (by simp only [crossingSgn, hpos, ↓reduceIte]), ?_⟩
      simp only [crossingSgn, hpos, ↓reduceIte]; linarith

private noncomputable def crossingAlpha (a : ℤ) (b : ℕ)
    (xr : ℝ × Fin (Int.natAbs (a - b))) : ℝ :=
  if crossingSgn a b xr.1 = 1 then
    ((2 * (xr.2 : ℕ) + 1 : ℕ) : ℝ) * (b : ℝ) * Real.pi / (Int.natAbs (a - b) : ℝ)
  else
    ((2 * (xr.2 : ℕ) : ℕ) : ℝ) * (b : ℝ) * Real.pi / (Int.natAbs (a - b) : ℝ)

private lemma crossingAlpha_cos {a : ℤ} {b : ℕ} (hb : 0 < b) (ha_ne_b : a ≠ (b : ℤ))
    (xr : ℝ × Fin (Int.natAbs (a - b))) :
    (crossingSgn a b xr.1 = 1 → Real.cos ((((a : ℝ) / b) - 1) * crossingAlpha a b xr) = -1) ∧
    (crossingSgn a b xr.1 ≠ 1 → Real.cos ((((a : ℝ) / b) - 1) * crossingAlpha a b xr) = 1) := by
  rcases xr with ⟨θ, r⟩
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hd_pos : (0 : ℝ) < Int.natAbs (a - b) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr ha_ne_b))
  have hab_sub : ((a : ℝ) / b - 1) * (b : ℝ) = ((a - b : ℤ) : ℝ) := by
    push_cast; field_simp [hb0]
  have hsgn_sign : ((a - b : ℤ) : ℝ) / (Int.natAbs (a - b) : ℝ) = 1 ∨
      ((a - b : ℤ) : ℝ) / (Int.natAbs (a - b) : ℝ) = -1 := by
    rcases le_total 0 (a - b) with h0 | h0
    · left
      have : (Int.natAbs (a - b) : ℤ) = a - b := Int.ofNat_natAbs_of_nonneg h0
      have hcast : ((Int.natAbs (a - b) : ℕ) : ℝ) = ((a - b : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, this]
      rw [hcast, div_self (by linarith [hd_pos, hcast])]
    · right
      have : (Int.natAbs (a - b) : ℤ) = -(a - b) := Int.ofNat_natAbs_of_nonpos h0
      have hcast : ((Int.natAbs (a - b) : ℕ) : ℝ) = -((a - b : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, this, Int.cast_neg]
      rw [hcast, div_neg, div_self (by linarith [hd_pos, hcast])]
  constructor
  · intro h1
    dsimp [crossingAlpha]
    simp only [h1, ↓reduceIte]
    have harg : (((a : ℝ) / b) - 1) *
        (((2 * (r : ℕ) + 1 : ℕ) : ℝ) * (b : ℝ) * Real.pi / (Int.natAbs (a - b) : ℝ)) =
        (((a - b : ℤ) : ℝ) / (Int.natAbs (a - b) : ℝ)) *
          ((2 * (r : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
      calc (((a : ℝ) / b) - 1) *
            (((2 * (r : ℕ) + 1 : ℕ) : ℝ) * (b : ℝ) * Real.pi / (Int.natAbs (a - b) : ℝ))
          = ((((a : ℝ) / b) - 1) * (b : ℝ)) / (Int.natAbs (a - b) : ℝ) *
              ((2 * (r : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by ring
        _ = (((a - b : ℤ) : ℝ) / (Int.natAbs (a - b) : ℝ)) *
              ((2 * (r : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by rw [hab_sub]
    rw [harg]
    rcases hsgn_sign with hs | hs
    · rw [hs, one_mul]; push_cast
      have : (2 * ((r : ℕ) : ℝ) + 1) * Real.pi = 2 * ((r : ℕ) : ℝ) * Real.pi + Real.pi := by ring
      rw [this, Real.cos_add_pi]
      have : 2 * ((r : ℕ) : ℝ) * Real.pi = ((r : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_nat_mul_two_pi]
    · rw [hs]
      have : -1 * ((2 * (r : ℕ) + 1 : ℕ) : ℝ) * Real.pi =
          -(((2 * (r : ℕ) + 1 : ℕ) : ℝ) * Real.pi) := by ring
      rw [this, Real.cos_neg]; push_cast
      have : (2 * ((r : ℕ) : ℝ) + 1) * Real.pi = 2 * ((r : ℕ) : ℝ) * Real.pi + Real.pi := by ring
      rw [this, Real.cos_add_pi]
      have : 2 * ((r : ℕ) : ℝ) * Real.pi = ((r : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_nat_mul_two_pi]
  · intro hne1
    dsimp [crossingAlpha]
    simp only [hne1, ↓reduceIte]
    have harg : (((a : ℝ) / b) - 1) *
        (((2 * (r : ℕ) : ℕ) : ℝ) * (b : ℝ) * Real.pi / (Int.natAbs (a - b) : ℝ)) =
        (((a - b : ℤ) : ℝ) / (Int.natAbs (a - b) : ℝ)) *
          ((2 * (r : ℕ) : ℕ) : ℝ) * Real.pi := by
      calc (((a : ℝ) / b) - 1) *
            (((2 * (r : ℕ) : ℕ) : ℝ) * (b : ℝ) * Real.pi / (Int.natAbs (a - b) : ℝ))
          = ((((a : ℝ) / b) - 1) * (b : ℝ)) / (Int.natAbs (a - b) : ℝ) *
              ((2 * (r : ℕ) : ℕ) : ℝ) * Real.pi := by ring
        _ = (((a - b : ℤ) : ℝ) / (Int.natAbs (a - b) : ℝ)) *
              ((2 * (r : ℕ) : ℕ) : ℝ) * Real.pi := by rw [hab_sub]
    rw [harg]
    rcases hsgn_sign with hs | hs
    · rw [hs, one_mul]; push_cast
      have : 2 * ((r : ℕ) : ℝ) * Real.pi = ((r : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_nat_mul_two_pi]
    · rw [hs]
      have : -1 * ((2 * (r : ℕ) : ℕ) : ℝ) * Real.pi =
          -(((2 * (r : ℕ) : ℕ) : ℝ) * Real.pi) := by ring
      rw [this, Real.cos_neg]; push_cast
      have : 2 * ((r : ℕ) : ℝ) * Real.pi = ((r : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_nat_mul_two_pi]

private noncomputable def crossingPoint (a : ℤ) (b : ℕ)
    (xr : ℝ × Fin (Int.natAbs (a - b))) : ℝ × ℝ :=
  oneCircleEnvelope ((a : ℝ) / b) (crossingAlpha a b xr + (b : ℝ) * xr.1)

private lemma crossingPoint_wrap_props {a : ℤ} {b : ℕ} (hb : 0 < b) (ha0 : a ≠ 0)
    (ha_ne_b : a ≠ (b : ℤ)) (ha_ne_negb : a ≠ -(b : ℤ))
    {xr : ℝ × Fin (Int.natAbs (a - b))}
    (hθ : xr.1 ∈ halfAngleSet (min a.natAbs b) (max a.natAbs b)) :
    wrapPeriod b (crossingAlpha a b xr + (b : ℝ) * xr.1) ≠
      wrapPeriod b (crossingAlpha a b xr - (b : ℝ) * xr.1) ∧
    oneCircleEnvelope ((a : ℝ) / b) (wrapPeriod b (crossingAlpha a b xr + (b : ℝ) * xr.1)) =
      crossingPoint a b xr ∧
    oneCircleEnvelope ((a : ℝ) / b) (wrapPeriod b (crossingAlpha a b xr - (b : ℝ) * xr.1)) =
      crossingPoint a b xr := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hmn1_add : (a : ℝ) / b + 1 ≠ 0 := by
    intro h; apply ha_ne_negb
    have : (a : ℝ) = -(b : ℝ) := by
      have := (div_eq_iff hb0).mp (eq_neg_of_add_eq_zero_left h); linarith
    exact Int.cast_inj.mp (by simpa using this)
  rcases xr with ⟨θ, r⟩
  dsimp only at hθ ⊢
  let α := crossingAlpha a b (θ, r)
  let δ := (b : ℝ) * θ
  have ht_ne : wrapPeriod b (α + δ) ≠ wrapPeriod b (α - δ) := by
    intro heq
    obtain ⟨k, hk⟩ := (wrapPeriod_eq_iff hb (α + δ) (α - δ)).mp heq
    have hdiff : (α + δ) - (α - δ) = 2 * (b : ℝ) * θ := by dsimp [δ]; ring
    rw [hdiff] at hk
    have h2θ : 2 * θ = (k : ℝ) * (2 * Real.pi) :=
      mul_right_cancel₀ hb0 (by linarith : 2 * θ * (b : ℝ) = (k : ℝ) * (2 * Real.pi) * (b : ℝ))
    have hθ_bounds : 0 < θ ∧ θ < Real.pi / 2 := hθ.1
    have h2θ_pos : 0 < 2 * θ := mul_pos two_pos hθ_bounds.1
    have h2θ_lt : 2 * θ < 2 * Real.pi := by linarith [hθ_bounds.2]
    have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hk_pos : 0 < k := by
      have hmul : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := by rw [← h2θ]; exact h2θ_pos
      exact Int.cast_pos.mp (pos_of_mul_pos_left hmul (le_of_lt h2pi))
    have hk_lt : k < 1 := by
      have hmul : (k : ℝ) * (2 * Real.pi) < ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [show ((1 : ℤ) : ℝ) * (2 * Real.pi) = 2 * Real.pi by norm_num, ← h2θ]; exact h2θ_lt
      exact Int.cast_lt.mp (lt_of_mul_lt_mul_right hmul (le_of_lt h2pi))
    omega
  have hmδ : ((a : ℝ) / b) * δ = (a : ℝ) * θ := by dsimp [δ]; field_simp [hb0]
  obtain ⟨hsgn_cases, hsgn_eq⟩ := crossingSgn_spec hb ha0 hθ
  have henv_mid : oneCircleEnvelope ((a : ℝ) / b) (α + δ) =
      oneCircleEnvelope ((a : ℝ) / b) (α - δ) := by
    refine oneCircleEnvelope_eq_of_midpoint_general hmn1_add ?_
    rcases hsgn_cases with h1 | hn1
    · left
      refine ⟨?_, (crossingAlpha_cos hb ha_ne_b (θ, r)).1 h1⟩
      rw [hmδ, hsgn_eq, h1]; dsimp [δ]; ring
    · right
      refine ⟨?_, (crossingAlpha_cos hb ha_ne_b (θ, r)).2 (by linarith)⟩
      rw [hmδ, hsgn_eq, hn1]; dsimp [δ]; ring
  exact ⟨ht_ne, oneCircleEnvelope_wrapPeriod a hb (α + δ),
    (oneCircleEnvelope_wrapPeriod a hb (α - δ)).trans henv_mid.symm⟩

private lemma crossingPoint_mapsTo {a : ℤ} {b : ℕ} (hb : 0 < b) (ha0 : a ≠ 0)
    (ha_ne_b : a ≠ (b : ℤ)) (ha_ne_negb : a ≠ -(b : ℤ)) :
    ∀ xr ∈ halfAngleSet (min a.natAbs b) (max a.natAbs b) ×ˢ
      (Set.univ : Set (Fin (Int.natAbs (a - b)))),
      crossingPoint a b xr ∈ crossingSet a b := by
  rintro xr ⟨hθ, _⟩
  obtain ⟨ht_ne, hw1, hw2⟩ := crossingPoint_wrap_props hb ha0 ha_ne_b ha_ne_negb (xr := xr) hθ
  exact ⟨_, wrapPeriod_mem_Ico hb _, _, wrapPeriod_mem_Ico hb _, ht_ne, hw1, hw2⟩

private lemma crossingPoint_injOn {a : ℤ} {b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a.natAbs b)
    (ha0 : a ≠ 0) (ha_ne_b : a ≠ (b : ℤ)) (ha_ne_negb : a ≠ -(b : ℤ)) :
    Set.InjOn (crossingPoint a b) (halfAngleSet (min a.natAbs b) (max a.natAbs b) ×ˢ
      (Set.univ : Set (Fin (Int.natAbs (a - b))))) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hd_pos : (0 : ℝ) < Int.natAbs (a - b) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr ha_ne_b))
  rintro ⟨θ₁, r₁⟩ ⟨hθ₁, _⟩ ⟨θ₂, r₂⟩ ⟨hθ₂, _⟩ heq
  dsimp only at hθ₁ hθ₂
  have hθ₁_bounds : 0 < θ₁ ∧ θ₁ < Real.pi / 2 := hθ₁.1
  have hθ₂_bounds : 0 < θ₂ ∧ θ₂ < Real.pi / 2 := hθ₂.1
  let s₁ := wrapPeriod b (crossingAlpha a b (θ₁, r₁) + (b : ℝ) * θ₁)
  let s₁' := wrapPeriod b (crossingAlpha a b (θ₁, r₁) - (b : ℝ) * θ₁)
  let s₂ := wrapPeriod b (crossingAlpha a b (θ₂, r₂) + (b : ℝ) * θ₂)
  let s₂' := wrapPeriod b (crossingAlpha a b (θ₂, r₂) - (b : ℝ) * θ₂)
  obtain ⟨hs₁_ne, hs₁_w, hs₁'_w⟩ :=
    crossingPoint_wrap_props hb ha0 ha_ne_b ha_ne_negb (xr := (θ₁, r₁)) hθ₁
  obtain ⟨hs₂_ne, hs₂_w, hs₂'_w⟩ :=
    crossingPoint_wrap_props hb ha0 ha_ne_b ha_ne_negb (xr := (θ₂, r₂)) hθ₂
  have hs₂_cases : s₂ = s₁ ∨ s₂ = s₁' := by
    rcases oneCircleEnvelope_no_triple_point hb hcop ha0 ha_ne_b ha_ne_negb
      (wrapPeriod_mem_Ico hb _) (wrapPeriod_mem_Ico hb _) (wrapPeriod_mem_Ico hb _)
      (hs₁_w.trans hs₁'_w.symm) (hs₁_w.trans (hs₂_w.trans heq.symm).symm) with h | h | h
    · exact False.elim (hs₁_ne h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hs₂'_cases : s₂' = s₁ ∨ s₂' = s₁' := by
    rcases oneCircleEnvelope_no_triple_point hb hcop ha0 ha_ne_b ha_ne_negb
      (wrapPeriod_mem_Ico hb _) (wrapPeriod_mem_Ico hb _) (wrapPeriod_mem_Ico hb _)
      (hs₁_w.trans hs₁'_w.symm) (hs₁_w.trans (hs₂'_w.trans heq.symm).symm) with h | h | h
    · exact False.elim (hs₁_ne h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hθ_eq : θ₁ = θ₂ := by
    have hpm : ∃ k : ℤ,
        (2 * (b : ℝ) * θ₂ - 2 * (b : ℝ) * θ₁ = (k : ℝ) * (2 * (b : ℝ) * Real.pi)) ∨
        (2 * (b : ℝ) * θ₂ + 2 * (b : ℝ) * θ₁ = (k : ℝ) * (2 * (b : ℝ) * Real.pi)) := by
      rcases hs₂_cases with h21 | h21' <;> rcases hs₂'_cases with h2'1 | h2'1'
      · exact False.elim (hs₂_ne (h21.trans h2'1.symm))
      · obtain ⟨k1, hk1⟩ := (wrapPeriod_eq_iff hb _ _).mp h21
        obtain ⟨k2, hk2⟩ := (wrapPeriod_eq_iff hb _ _).mp h2'1'
        refine ⟨k1 - k2, Or.inl ?_⟩
        push_cast; linarith
      · obtain ⟨k1, hk1⟩ := (wrapPeriod_eq_iff hb _ _).mp h21'
        obtain ⟨k2, hk2⟩ := (wrapPeriod_eq_iff hb _ _).mp h2'1
        refine ⟨k1 - k2, Or.inr ?_⟩
        push_cast; linarith
      · exact False.elim (hs₂_ne (h21'.trans h2'1'.symm))
    have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    obtain ⟨k, hk | hk⟩ := hpm
    · have hdiff : 2 * (θ₂ - θ₁) = (k : ℝ) * (2 * Real.pi) :=
        mul_right_cancel₀ hb0
          (by linarith : 2 * (θ₂ - θ₁) * (b : ℝ) = (k : ℝ) * (2 * Real.pi) * (b : ℝ))
      have hk_lt : k < 1 := by
        have hmul : (k : ℝ) * (2 * Real.pi) < ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [show ((1 : ℤ) : ℝ) * (2 * Real.pi) = 2 * Real.pi by norm_num, ← hdiff]
          linarith [hθ₁_bounds.1, hθ₂_bounds.2]
        exact Int.cast_lt.mp (lt_of_mul_lt_mul_right hmul (le_of_lt h2pi))
      have hk_gt : -1 < k := by
        have hmul : ((-1 : ℤ) : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
          rw [show ((-1 : ℤ) : ℝ) * (2 * Real.pi) = -(2 * Real.pi) by norm_num, ← hdiff]
          linarith [hθ₁_bounds.2, hθ₂_bounds.1]
        exact Int.cast_lt.mp (lt_of_mul_lt_mul_right hmul (le_of_lt h2pi))
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero, zero_mul] at hdiff
      linarith
    · have hsum : 2 * (θ₂ + θ₁) = (k : ℝ) * (2 * Real.pi) :=
        mul_right_cancel₀ hb0
          (by linarith : 2 * (θ₂ + θ₁) * (b : ℝ) = (k : ℝ) * (2 * Real.pi) * (b : ℝ))
      have hk_gt : 0 < k := by
        have hmul : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := by
          rw [← hsum]; linarith [hθ₁_bounds.1, hθ₂_bounds.1]
        exact Int.cast_pos.mp (pos_of_mul_pos_left hmul (le_of_lt h2pi))
      have hk_lt : k < 1 := by
        have hmul : (k : ℝ) * (2 * Real.pi) < ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [show ((1 : ℤ) : ℝ) * (2 * Real.pi) = 2 * Real.pi by norm_num, ← hsum]
          linarith [hθ₁_bounds.2, hθ₂_bounds.2]
        exact Int.cast_lt.mp (lt_of_mul_lt_mul_right hmul (le_of_lt h2pi))
      omega
  subst hθ_eq
  have hs₂_eq_s₁ : s₂ = s₁ := by
    rcases hs₂_cases with h | h
    · exact h
    · obtain ⟨k, hk⟩ := (wrapPeriod_eq_iff hb _ _).mp h
      rcases hs₂'_cases with h' | h'
      · obtain ⟨k', hk'⟩ := (wrapPeriod_eq_iff hb _ _).mp h'
        have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
        have h4θ : 4 * θ₁ = ((k - k' : ℤ) : ℝ) * (2 * Real.pi) :=
          mul_right_cancel₀ hb0
            (by push_cast; linarith :
              4 * θ₁ * (b : ℝ) = ((k - k' : ℤ) : ℝ) * (2 * Real.pi) * (b : ℝ))
        have hk_pos : 0 < k - k' := by
          have hmul : (0 : ℝ) < ((k - k' : ℤ) : ℝ) * (2 * Real.pi) := by
            rw [← h4θ]; linarith [hθ₁_bounds.1]
          exact Int.cast_pos.mp (pos_of_mul_pos_left hmul (le_of_lt h2pi))
        have hk_lt : k - k' < 1 := by
          have hmul : ((k - k' : ℤ) : ℝ) * (2 * Real.pi) < ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
            rw [show ((1 : ℤ) : ℝ) * (2 * Real.pi) = 2 * Real.pi by norm_num, ← h4θ]
            linarith [hθ₁_bounds.2]
          exact Int.cast_lt.mp (lt_of_mul_lt_mul_right hmul (le_of_lt h2pi))
        omega
      · exact False.elim (hs₂_ne (h.trans h'.symm))
  obtain ⟨k, hk⟩ := (wrapPeriod_eq_iff hb _ _).mp hs₂_eq_s₁
  have halpha_diff : crossingAlpha a b (θ₁, r₂) - crossingAlpha a b (θ₁, r₁) =
      (k : ℝ) * (2 * (b : ℝ) * Real.pi) := by linarith
  have hmul_zero :
      2 * ((r₂ : ℕ) : ℤ) - 2 * ((r₁ : ℕ) : ℤ) = k * (2 * (Int.natAbs (a - b) : ℤ)) →
      (r₁ : ℕ) = (r₂ : ℕ) := by
    intro hk_eq
    have hd_nonneg : (0 : ℤ) ≤ 2 * (Int.natAbs (a - b) : ℤ) := by omega
    have hr1_lt : ((r₁ : ℕ) : ℤ) < Int.natAbs (a - b) := by have := r₁.isLt; omega
    have hr2_lt : ((r₂ : ℕ) : ℤ) < Int.natAbs (a - b) := by have := r₂.isLt; omega
    have hk0 : k = 0 := by
      by_contra hne_k
      rcases lt_or_gt_of_ne hne_k with hneg | hpos
      · have hle : k * (2 * (Int.natAbs (a - b) : ℤ)) ≤ (-1) * (2 * (Int.natAbs (a - b) : ℤ)) :=
          mul_le_mul_of_nonneg_right (by omega) hd_nonneg
        linarith [Int.natCast_nonneg (r₁ : ℕ), Int.natCast_nonneg (r₂ : ℕ)]
      · have hle : 1 * (2 * (Int.natAbs (a - b) : ℤ)) ≤ k * (2 * (Int.natAbs (a - b) : ℤ)) :=
          mul_le_mul_of_nonneg_right (by omega) hd_nonneg
        linarith [Int.natCast_nonneg (r₁ : ℕ), Int.natCast_nonneg (r₂ : ℕ)]
    rw [hk0, zero_mul] at hk_eq
    omega
  have hr_eq : r₁ = r₂ := by
    ext
    dsimp [crossingAlpha] at halpha_diff
    split_ifs at halpha_diff with hs1
    · have hmul : ((2 * (r₂ : ℕ) + 1 : ℕ) : ℝ) - ((2 * (r₁ : ℕ) + 1 : ℕ) : ℝ) =
          (k : ℝ) * (2 * (Int.natAbs (a - b) : ℝ)) := by
        have h1 : (((2 * (r₂ : ℕ) + 1 : ℕ) : ℝ) - ((2 * (r₁ : ℕ) + 1 : ℕ) : ℝ)) *
            ((b : ℝ) * Real.pi) =
            ((k : ℝ) * (2 * (Int.natAbs (a - b) : ℝ))) * ((b : ℝ) * Real.pi) := by
          have := congrArg (fun x ↦ x * (Int.natAbs (a - b) : ℝ)) halpha_diff
          field_simp [ne_of_gt hd_pos] at this ⊢
          linarith
        exact mul_right_cancel₀ (mul_ne_zero hb0 Real.pi_ne_zero) h1
      have hmul_int : (2 * ((r₂ : ℕ) : ℤ) + 1) - (2 * ((r₁ : ℕ) : ℤ) + 1) =
          k * (2 * (Int.natAbs (a - b) : ℤ)) := by
        refine (Int.cast_inj (α := ℝ)).mp ?_
        push_cast at hmul ⊢
        have hcast : |((a : ℝ) - (b : ℝ))| = (Int.natAbs (a - b) : ℝ) := by
          have : ((a - b : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) := by push_cast; ring
          rw [← this, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [hcast]
        exact hmul
      exact hmul_zero (by linarith)
    · have hmul : ((2 * (r₂ : ℕ) : ℕ) : ℝ) - ((2 * (r₁ : ℕ) : ℕ) : ℝ) =
          (k : ℝ) * (2 * (Int.natAbs (a - b) : ℝ)) := by
        have h1 : (((2 * (r₂ : ℕ) : ℕ) : ℝ) - ((2 * (r₁ : ℕ) : ℕ) : ℝ)) *
            ((b : ℝ) * Real.pi) =
            ((k : ℝ) * (2 * (Int.natAbs (a - b) : ℝ))) * ((b : ℝ) * Real.pi) := by
          have := congrArg (fun x ↦ x * (Int.natAbs (a - b) : ℝ)) halpha_diff
          field_simp [ne_of_gt hd_pos] at this ⊢
          linarith
        exact mul_right_cancel₀ (mul_ne_zero hb0 Real.pi_ne_zero) h1
      have hmul_int : (2 * ((r₂ : ℕ) : ℤ)) - (2 * ((r₁ : ℕ) : ℤ)) =
          k * (2 * (Int.natAbs (a - b) : ℤ)) := by
        refine (Int.cast_inj (α := ℝ)).mp ?_
        push_cast at hmul ⊢
        have hcast : |((a : ℝ) - (b : ℝ))| = (Int.natAbs (a - b) : ℝ) := by
          have : ((a - b : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) := by push_cast; ring
          rw [← this, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [hcast]
        exact hmul
      exact hmul_zero hmul_int
  rw [hr_eq]

private lemma exists_alpha_index {a : ℤ} {b : ℕ} (hb : 0 < b) (ha_ne_b : a ≠ (b : ℤ))
    (θ : ℝ) (α_eff : ℝ)
    (hcos_eff :
      (crossingSgn a b θ = 1 → Real.cos ((((a : ℝ) / b) - 1) * α_eff) = -1) ∧
      (crossingSgn a b θ ≠ 1 → Real.cos ((((a : ℝ) / b) - 1) * α_eff) = 1)) :
    ∃ r : Fin (Int.natAbs (a - b)), wrapPeriod b α_eff = crossingAlpha a b (θ, r) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hd_pos : (0 : ℝ) < Int.natAbs (a - b) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr ha_ne_b))
  have hα_wrap_mem := wrapPeriod_mem_Ico hb α_eff
  have hcos_wrap : Real.cos ((((a : ℝ) / b) - 1) * wrapPeriod b α_eff) =
      Real.cos ((((a : ℝ) / b) - 1) * α_eff) := by
    unfold wrapPeriod
    have harg : (((a : ℝ) / b) - 1) *
        (α_eff - (⌊α_eff / (2 * (b : ℝ) * Real.pi)⌋ : ℝ) * (2 * (b : ℝ) * Real.pi)) =
        (((a : ℝ) / b) - 1) * α_eff +
          ((-(⌊α_eff / (2 * (b : ℝ) * Real.pi)⌋ * (a - b)) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hb0]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hab_sub : ((a : ℝ) / b - 1) * (b : ℝ) = ((a - b : ℤ) : ℝ) := by
    push_cast; field_simp [hb0]
  have hd_cast : |(a - b : ℝ)| = (Int.natAbs (a - b) : ℝ) := by
    have : ((a - b : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) := by push_cast; ring
    rw [← this, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  by_cases hs1 : crossingSgn a b θ = 1
  · have hcos1 := hcos_wrap.trans (hcos_eff.1 hs1)
    rw [cos_eq_neg_one_iff_int] at hcos1
    obtain ⟨k, hk⟩ := hcos1
    have hpos_val : 0 ≤ wrapPeriod b α_eff := hα_wrap_mem.1
    have hlt_val : wrapPeriod b α_eff < 2 * (b : ℝ) * Real.pi := hα_wrap_mem.2
    have hmul_b : ((a - b : ℤ) : ℝ) * wrapPeriod b α_eff =
        ((2 * k + 1 : ℤ) : ℝ) * (b : ℝ) * Real.pi := by
      have := congrArg (fun x ↦ x * (b : ℝ)) hk
      have h1 : (((a : ℝ) / b) - 1) * wrapPeriod b α_eff * (b : ℝ) =
          ((a - b : ℤ) : ℝ) * wrapPeriod b α_eff := by
        calc (((a : ℝ) / b) - 1) * wrapPeriod b α_eff * (b : ℝ)
            = (((a : ℝ) / b - 1) * (b : ℝ)) * wrapPeriod b α_eff := by ring
          _ = ((a - b : ℤ) : ℝ) * wrapPeriod b α_eff := by rw [hab_sub]
      rw [h1] at this; push_cast at this ⊢; linarith
    have habs_eq : (Int.natAbs (a - b) : ℝ) * wrapPeriod b α_eff =
        (Int.natAbs (2 * k + 1) : ℝ) * (b : ℝ) * Real.pi := by
      have := congrArg abs hmul_b
      rw [abs_mul, abs_of_nonneg hpos_val, abs_mul, abs_mul,
        abs_of_pos hb_pos, abs_of_pos Real.pi_pos,
        show |((a - b : ℤ) : ℝ)| = (Int.natAbs (a - b) : ℝ) by push_cast; exact hd_cast,
        show |((2 * k + 1 : ℤ) : ℝ)| = (Int.natAbs (2 * k + 1) : ℝ) by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]] at this
      exact this
    have hodd_nat : Int.natAbs (2 * k + 1) % 2 = 1 := by omega
    have hlt_2d : Int.natAbs (2 * k + 1) < 2 * Int.natAbs (a - b) := by
      have hmul_lt : (Int.natAbs (2 * k + 1) : ℝ) * ((b : ℝ) * Real.pi) <
          (2 * Int.natAbs (a - b) : ℝ) * ((b : ℝ) * Real.pi) := by
        have h1 : (Int.natAbs (a - b) : ℝ) * wrapPeriod b α_eff <
            (Int.natAbs (a - b) : ℝ) * (2 * (b : ℝ) * Real.pi) :=
          mul_lt_mul_of_pos_left hlt_val hd_pos
        linarith [habs_eq, h1, show (Int.natAbs (2 * k + 1) : ℝ) * ((b : ℝ) * Real.pi) =
          (Int.natAbs (2 * k + 1) : ℝ) * (b : ℝ) * Real.pi by ring]
      have h2 : ((Int.natAbs (2 * k + 1) : ℕ) : ℝ) < ((2 * Int.natAbs (a - b) : ℕ) : ℝ) := by
        have := lt_of_mul_lt_mul_right hmul_lt (le_of_lt (mul_pos hb_pos Real.pi_pos))
        push_cast; exact this
      exact Nat.cast_lt.mp h2
    let r_nat := Int.natAbs (2 * k + 1) / 2
    have hr_lt : r_nat < Int.natAbs (a - b) := by omega
    have hr_eq_odd : 2 * r_nat + 1 = Int.natAbs (2 * k + 1) := by omega
    refine ⟨⟨r_nat, hr_lt⟩, ?_⟩
    dsimp [crossingAlpha]
    simp only [hs1, ↓reduceIte]
    rw [hr_eq_odd]
    exact (eq_div_iff (ne_of_gt hd_pos)).mpr (by linarith)
  · have hcos1 := hcos_wrap.trans (hcos_eff.2 hs1)
    rw [Real.cos_eq_one_iff] at hcos1
    obtain ⟨k, hk⟩ := hcos1
    have hpos_val : 0 ≤ wrapPeriod b α_eff := hα_wrap_mem.1
    have hlt_val : wrapPeriod b α_eff < 2 * (b : ℝ) * Real.pi := hα_wrap_mem.2
    have hmul_b : ((a - b : ℤ) : ℝ) * wrapPeriod b α_eff =
        ((2 * k : ℤ) : ℝ) * (b : ℝ) * Real.pi := by
      have := congrArg (fun x ↦ x * (b : ℝ)) hk
      have h1 : (((a : ℝ) / b) - 1) * wrapPeriod b α_eff * (b : ℝ) =
          ((a - b : ℤ) : ℝ) * wrapPeriod b α_eff := by
        calc (((a : ℝ) / b) - 1) * wrapPeriod b α_eff * (b : ℝ)
            = (((a : ℝ) / b - 1) * (b : ℝ)) * wrapPeriod b α_eff := by ring
          _ = ((a - b : ℤ) : ℝ) * wrapPeriod b α_eff := by rw [hab_sub]
      rw [h1] at this; push_cast at this ⊢; linarith
    have habs_eq : (Int.natAbs (a - b) : ℝ) * wrapPeriod b α_eff =
        (Int.natAbs (2 * k) : ℝ) * (b : ℝ) * Real.pi := by
      have := congrArg abs hmul_b
      rw [abs_mul, abs_of_nonneg hpos_val, abs_mul, abs_mul,
        abs_of_pos hb_pos, abs_of_pos Real.pi_pos,
        show |((a - b : ℤ) : ℝ)| = (Int.natAbs (a - b) : ℝ) by push_cast; exact hd_cast,
        show |((2 * k : ℤ) : ℝ)| = (Int.natAbs (2 * k) : ℝ) by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]] at this
      exact this
    have heven_nat : Int.natAbs (2 * k) % 2 = 0 := by omega
    have hlt_2d : Int.natAbs (2 * k) < 2 * Int.natAbs (a - b) := by
      have hmul_lt : (Int.natAbs (2 * k) : ℝ) * ((b : ℝ) * Real.pi) <
          (2 * Int.natAbs (a - b) : ℝ) * ((b : ℝ) * Real.pi) := by
        have h1 : (Int.natAbs (a - b) : ℝ) * wrapPeriod b α_eff <
            (Int.natAbs (a - b) : ℝ) * (2 * (b : ℝ) * Real.pi) :=
          mul_lt_mul_of_pos_left hlt_val hd_pos
        linarith [habs_eq, h1, show (Int.natAbs (2 * k) : ℝ) * ((b : ℝ) * Real.pi) =
          (Int.natAbs (2 * k) : ℝ) * (b : ℝ) * Real.pi by ring]
      have h2 : ((Int.natAbs (2 * k) : ℕ) : ℝ) < ((2 * Int.natAbs (a - b) : ℕ) : ℝ) := by
        have := lt_of_mul_lt_mul_right hmul_lt (le_of_lt (mul_pos hb_pos Real.pi_pos))
        push_cast; exact this
      exact Nat.cast_lt.mp h2
    let r_nat := Int.natAbs (2 * k) / 2
    have hr_lt : r_nat < Int.natAbs (a - b) := by omega
    have hr_eq_even : 2 * r_nat = Int.natAbs (2 * k) := by omega
    refine ⟨⟨r_nat, hr_lt⟩, ?_⟩
    dsimp [crossingAlpha]
    simp only [hs1, ↓reduceIte]
    rw [hr_eq_even]
    exact (eq_div_iff (ne_of_gt hd_pos)).mpr (by linarith)

private lemma crossingPoint_surjOn {a : ℤ} {b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a.natAbs b)
    (ha0 : a ≠ 0) (ha_ne_b : a ≠ (b : ℤ)) (ha_ne_negb : a ≠ -(b : ℤ))
    (hpq : min a.natAbs b < max a.natAbs b) :
    ∀ w ∈ crossingSet a b,
      ∃ xr ∈ halfAngleSet (min a.natAbs b) (max a.natAbs b) ×ˢ
        (Set.univ : Set (Fin (Int.natAbs (a - b)))),
        crossingPoint a b xr = w := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  let p := min a.natAbs b
  let q := max a.natAbs b
  intro w hw
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, hw1, hw2⟩ := hw
  obtain ⟨hsinδ, hcases⟩ := (oneCircleEnvelope_eq_iff_midpoint hb hcop ha0 ha_ne_negb
    ht₁ ht₂ hne).mp (hw1.trans hw2.symm)
  let δ := (t₁ - t₂) / 2
  let α := (t₁ + t₂) / 2
  let θ₀ := |δ| / (b : ℝ)
  have hδ_ne : δ ≠ 0 := by dsimp [δ]; intro h0; apply hne; linarith
  have hθ₀_pos : 0 < θ₀ := div_pos (abs_pos.mpr hδ_ne) hb_pos
  have hθ₀_lt_pi : θ₀ < Real.pi := by
    dsimp [θ₀, δ]
    rw [div_lt_iff₀ hb_pos, abs_div, abs_two, div_lt_iff₀ two_pos, abs_lt]
    constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hbθ₀ : (b : ℝ) * θ₀ = |δ| := by dsimp [θ₀]; field_simp [hb0]
  have haθ₀ : (a : ℝ) * θ₀ = ((a : ℝ) / b) * |δ| := by rw [← hbθ₀]; field_simp [hb0]
  have hsin_a₀ : |Real.sin ((a : ℝ) * θ₀)| = |Real.sin (((a : ℝ) / b) * δ)| := by
    rcases le_total 0 δ with hδ0 | hδ0
    · rw [haθ₀, abs_of_nonneg hδ0]
    · rw [haθ₀, abs_of_nonpos hδ0, mul_neg, Real.sin_neg, abs_neg]
  have hsin_b₀ : |Real.sin ((b : ℝ) * θ₀)| = |Real.sin δ| := by rw [hbθ₀, abs_sin_abs]
  have hsin_rel₀ : (q : ℝ) * |Real.sin ((p : ℝ) * θ₀)| = (p : ℝ) * |Real.sin ((q : ℝ) * θ₀)| ∧
      Real.sin ((p : ℝ) * θ₀) ≠ 0 := by
    change ((max a.natAbs b : ℕ) : ℝ) * |Real.sin (((min a.natAbs b : ℕ) : ℝ) * θ₀)| =
        ((min a.natAbs b : ℕ) : ℝ) * |Real.sin (((max a.natAbs b : ℕ) : ℝ) * θ₀)| ∧
      Real.sin (((min a.natAbs b : ℕ) : ℝ) * θ₀) ≠ 0
    rw [halfAngleSet_symm hb ha0]
    refine ⟨?_, ?_⟩
    · rw [hsin_a₀, hsin_b₀]
      have ha_cast : |(a : ℝ)| = (a.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [← ha_cast]
      rcases hcases with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · rw [hpos, abs_mul, abs_div, abs_of_pos hb_pos]; field_simp [hb0]; ring
      · rw [hneg, abs_mul, abs_neg, abs_div, abs_of_pos hb_pos]; field_simp [hb0]; ring
    · intro h0
      apply hsinδ
      have : |Real.sin δ| = 0 := by rw [← hsin_b₀, h0, abs_zero]
      exact abs_eq_zero.mp this
  have hθ₀_ne_mid : θ₀ ≠ Real.pi / 2 := by
    intro hmid
    rw [hmid] at hsin_rel₀
    obtain ⟨heq, hne_p⟩ := hsin_rel₀
    rcases Nat.even_or_odd p with ⟨k, hp_eq⟩ | ⟨k, hp_eq⟩
    · apply hne_p
      have : (p : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi := by
        have : (p : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show p = 2 * k by omega)
        rw [this]; ring
      rw [this, Real.sin_nat_mul_pi]
    · have hq_even : ∃ m : ℕ, q = 2 * m := by
        rcases Nat.even_or_odd q with ⟨m, hq_eq⟩ | ⟨m, hq_eq⟩
        · exact ⟨m, by omega⟩
        · have hsin1 : |Real.sin ((p : ℝ) * (Real.pi / 2))| = 1 := by
            have hp_int : (p : ℝ) * (Real.pi / 2) = Real.pi / 2 + (k : ℤ) * Real.pi := by
              have : (p : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hp_eq
              push_cast; rw [this]; ring
            rw [hp_int, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
              one_mul, Real.sin_pi_div_two, abs_one]
          have hsin2 : |Real.sin ((q : ℝ) * (Real.pi / 2))| = 1 := by
            have hq_int : (q : ℝ) * (Real.pi / 2) = Real.pi / 2 + (m : ℤ) * Real.pi := by
              have : (q : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hq_eq
              push_cast; rw [this]; ring
            rw [hq_int, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
              one_mul, Real.sin_pi_div_two, abs_one]
          rw [hsin1, hsin2, mul_one, mul_one] at heq
          have : q = p := Nat.cast_inj.mp heq
          omega
      obtain ⟨m, hq_eq⟩ := hq_even
      have : (q : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi := by
        have : (q : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hq_eq
        rw [this]; ring
      rw [this, Real.sin_nat_mul_pi, abs_zero, mul_zero] at heq
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le p) hpq)
      have : |Real.sin ((p : ℝ) * (Real.pi / 2))| = 0 := by nlinarith
      exact hne_p (abs_eq_zero.mp this)
  let θ := min θ₀ (Real.pi - θ₀)
  have hθ_mem : θ ∈ halfAngleSet p q := by
    have hsin_fold : ∀ n : ℕ, |Real.sin ((n : ℝ) * (Real.pi - θ₀))| =
        |Real.sin ((n : ℝ) * θ₀)| := by
      intro n
      have : (n : ℝ) * (Real.pi - θ₀) = (n : ℝ) * Real.pi - (n : ℝ) * θ₀ := by ring
      rw [this, Real.sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul]
    rcases lt_or_gt_of_ne hθ₀_ne_mid with hlt | hgt
    · have hθ_eq : θ = θ₀ := min_eq_left (by linarith)
      rw [hθ_eq]
      exact ⟨⟨hθ₀_pos, hlt⟩, hsin_rel₀⟩
    · have hθ_eq : θ = Real.pi - θ₀ := min_eq_right (by linarith)
      rw [hθ_eq]
      refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [hsin_fold p, hsin_fold q]; exact hsin_rel₀.1
      · intro h0
        apply hsin_rel₀.2
        have : |Real.sin ((p : ℝ) * θ₀)| = 0 := by rw [← hsin_fold p, h0, abs_zero]
        exact abs_eq_zero.mp this
  let α_eff := if θ₀ < Real.pi / 2 then α else α + (b : ℝ) * Real.pi
  have hcos_eff :
      (crossingSgn a b θ = 1 → Real.cos ((((a : ℝ) / b) - 1) * α_eff) = -1) ∧
      (crossingSgn a b θ ≠ 1 → Real.cos ((((a : ℝ) / b) - 1) * α_eff) = 1) := by
    obtain ⟨hsgn_cases, hsgn_eq⟩ := crossingSgn_spec hb ha0 hθ_mem
    have hθ_mem' : θ ∈ halfAngleSet (min a.natAbs b) (max a.natAbs b) := hθ_mem
    have hsin_b_ne : Real.sin ((b : ℝ) * θ) ≠ 0 := ((halfAngleSet_symm hb ha0 θ).mp hθ_mem'.2).2
    have hsin_b₀_ne : Real.sin ((b : ℝ) * θ₀) ≠ 0 := by
      rw [hbθ₀]
      rcases le_total 0 δ with hδ0 | hδ0
      · rw [abs_of_nonneg hδ0]; exact hsinδ
      · rw [abs_of_nonpos hδ0, Real.sin_neg, neg_ne_zero]; exact hsinδ
    have hratio₀ : Real.sin ((a : ℝ) * θ₀) / Real.sin ((b : ℝ) * θ₀) =
        Real.sin (((a : ℝ) / b) * δ) / Real.sin δ := by
      rcases le_total 0 δ with hδ0 | hδ0
      · rw [haθ₀, hbθ₀, abs_of_nonneg hδ0]
      · rw [haθ₀, hbθ₀, abs_of_nonpos hδ0, mul_neg, Real.sin_neg, Real.sin_neg,
          neg_div_neg_eq]
    by_cases hlt : θ₀ < Real.pi / 2
    · have hθ_eq : θ = θ₀ := min_eq_left (by linarith)
      have hα_eq : α_eff = α := by simp only [α_eff, hlt, ↓reduceIte]
      rw [hα_eq]
      have hratio_eq : Real.sin (((a : ℝ) / b) * δ) =
          crossingSgn a b θ * ((a : ℝ) / b) * Real.sin δ := by
        have h1 : Real.sin ((a : ℝ) * θ) / Real.sin ((b : ℝ) * θ) =
            crossingSgn a b θ * ((a : ℝ) / b) := by
          rw [hsgn_eq]; field_simp [hsin_b_ne]
        rw [hθ_eq, hratio₀] at h1
        exact (div_eq_iff hsinδ).mp (by simpa [δ, ← hθ_eq] using h1)
      rcases hcases with ⟨hpos, hcos⟩ | ⟨hneg, hcos⟩
      · have hs1 : crossingSgn a b θ = 1 := by
          rcases hsgn_cases with h | h
          · exact h
          · rw [h] at hratio_eq
            have : ((a : ℝ) / b) * Real.sin δ = 0 := by linarith
            have : (a : ℝ) / b = 0 := (mul_eq_zero.mp this).resolve_right hsinδ
            have : (a : ℝ) = 0 := (div_eq_zero_iff.mp this).resolve_right hb0
            exact False.elim (ha0 (Int.cast_eq_zero.mp this))
        exact ⟨fun _ ↦ hcos, fun hne ↦ False.elim (hne hs1)⟩
      · have hsn1 : crossingSgn a b θ ≠ 1 := by
          intro h1
          rw [h1] at hratio_eq
          have : ((a : ℝ) / b) * Real.sin δ = 0 := by linarith
          have : (a : ℝ) / b = 0 := (mul_eq_zero.mp this).resolve_right hsinδ
          have : (a : ℝ) = 0 := (div_eq_zero_iff.mp this).resolve_right hb0
          exact ha0 (Int.cast_eq_zero.mp this)
        exact ⟨fun h1 ↦ False.elim (hsn1 h1), fun _ ↦ hcos⟩
    · have hθ_eq : θ = Real.pi - θ₀ := min_eq_right (by linarith)
      have hα_eq : α_eff = α + (b : ℝ) * Real.pi := by simp only [α_eff, hlt, ↓reduceIte]
      rw [hα_eq]
      have hsin_a_shift : Real.sin ((a : ℝ) * (Real.pi - θ₀)) =
          (-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ (b : ℤ) * (-Real.sin ((a : ℝ) * θ₀)) := by
        have ha_int : (a : ℝ) * (Real.pi - θ₀) = -((a : ℝ) * θ₀) + (a : ℝ) * Real.pi := by ring
        rw [ha_int, Real.sin_add_int_mul_pi, Real.sin_neg]
        have : (-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ (b : ℤ) = (-1 : ℝ) ^ a := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), sub_add_cancel]
        rw [this]
      have hsin_b_shift : Real.sin ((b : ℝ) * (Real.pi - θ₀)) =
          (-1 : ℝ) ^ (b : ℤ) * (-Real.sin ((b : ℝ) * θ₀)) := by
        have hb_int : (b : ℝ) * (Real.pi - θ₀) = -((b : ℝ) * θ₀) + ((b : ℤ) : ℝ) * Real.pi := by
          push_cast; ring
        rw [hb_int, Real.sin_add_int_mul_pi, Real.sin_neg]
      have hcos_shift : Real.cos ((((a : ℝ) / b) - 1) * (α + (b : ℝ) * Real.pi)) =
          (-1 : ℝ) ^ (a - b) * Real.cos ((((a : ℝ) / b) - 1) * α) := by
        have harg : (((a : ℝ) / b) - 1) * (α + (b : ℝ) * Real.pi) =
            (((a : ℝ) / b) - 1) * α + ((a - b : ℤ) : ℝ) * Real.pi := by
          push_cast; field_simp [hb0]
        rw [harg, Real.cos_add_int_mul_pi]
      have hpow_b_ne : (-1 : ℝ) ^ (b : ℤ) ≠ 0 := zpow_ne_zero _ (by norm_num)
      have hratio_shift : crossingSgn a b θ * ((a : ℝ) / b) * Real.sin δ =
          (-1 : ℝ) ^ (a - b) * Real.sin (((a : ℝ) / b) * δ) := by
        have h1 : Real.sin ((a : ℝ) * θ) =
            crossingSgn a b θ * ((a : ℝ) / b) * Real.sin ((b : ℝ) * θ) := hsgn_eq
        rw [hθ_eq, hsin_a_shift, hsin_b_shift] at h1
        have h2 : (-1 : ℝ) ^ (a - b) * Real.sin ((a : ℝ) * θ₀) =
            crossingSgn a b θ * ((a : ℝ) / b) * Real.sin ((b : ℝ) * θ₀) := by
          have h1' : ((-1 : ℝ) ^ (a - b) * Real.sin ((a : ℝ) * θ₀)) * (-(-1 : ℝ) ^ (b : ℤ)) =
              (crossingSgn a b θ * ((a : ℝ) / b) * Real.sin ((b : ℝ) * θ₀)) *
                (-(-1 : ℝ) ^ (b : ℤ)) := by
            calc ((-1 : ℝ) ^ (a - b) * Real.sin ((a : ℝ) * θ₀)) * (-(-1 : ℝ) ^ (b : ℤ))
                = (-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ (b : ℤ) * (-Real.sin ((a : ℝ) * θ₀)) := by ring
              _ = crossingSgn a b (Real.pi - θ₀) * ((a : ℝ) / b) *
                    ((-1 : ℝ) ^ (b : ℤ) * (-Real.sin ((b : ℝ) * θ₀))) := h1
              _ = (crossingSgn a b θ * ((a : ℝ) / b) * Real.sin ((b : ℝ) * θ₀)) *
                    (-(-1 : ℝ) ^ (b : ℤ)) := by rw [← hθ_eq]; ring
          exact mul_right_cancel₀ (neg_ne_zero.mpr hpow_b_ne) h1'
        have h4 := congrArg (fun x ↦ x / Real.sin ((b : ℝ) * θ₀)) h2
        have h5 : (-1 : ℝ) ^ (a - b) * (Real.sin ((a : ℝ) * θ₀) / Real.sin ((b : ℝ) * θ₀)) =
            crossingSgn a b θ * ((a : ℝ) / b) := by
          calc (-1 : ℝ) ^ (a - b) * (Real.sin ((a : ℝ) * θ₀) / Real.sin ((b : ℝ) * θ₀))
              = ((-1 : ℝ) ^ (a - b) * Real.sin ((a : ℝ) * θ₀)) / Real.sin ((b : ℝ) * θ₀) := by
                  ring
            _ = (crossingSgn a b θ * ((a : ℝ) / b) * Real.sin ((b : ℝ) * θ₀)) /
                  Real.sin ((b : ℝ) * θ₀) := h4
            _ = crossingSgn a b θ * ((a : ℝ) / b) := mul_div_cancel_right₀ _ hsin_b₀_ne
        rw [hratio₀] at h5
        have h6 := congrArg (fun x ↦ x * Real.sin δ) h5
        have h7 : (-1 : ℝ) ^ (a - b) * Real.sin (((a : ℝ) / b) * δ) =
            crossingSgn a b θ * ((a : ℝ) / b) * Real.sin δ := by
          calc (-1 : ℝ) ^ (a - b) * Real.sin (((a : ℝ) / b) * δ)
              = (-1 : ℝ) ^ (a - b) *
                  ((Real.sin (((a : ℝ) / b) * δ) / Real.sin δ) * Real.sin δ) := by
                  rw [div_mul_cancel₀ _ hsinδ]
            _ = ((-1 : ℝ) ^ (a - b) *
                  (Real.sin (((a : ℝ) / b) * δ) / Real.sin δ)) * Real.sin δ := by ring
            _ = (crossingSgn a b θ * ((a : ℝ) / b)) * Real.sin δ := h6
            _ = crossingSgn a b θ * ((a : ℝ) / b) * Real.sin δ := by ring
        exact h7.symm
      have hpow_even_odd : (-1 : ℝ) ^ (a - b) = 1 ∨ (-1 : ℝ) ^ (a - b) = -1 := by
        rcases Int.even_or_odd (a - b) with ⟨k, hk⟩ | ⟨k, hk⟩
        · left; rw [hk, ← two_mul, zpow_mul]; norm_num
        · right; rw [hk, zpow_add₀ (by norm_num), zpow_mul]; norm_num
      rw [hcos_shift]
      rcases hcases with ⟨hpos, hcos⟩ | ⟨hneg, hcos⟩ <;> rcases hpow_even_odd with hp1 | hpn1
      · constructor
        · intro _; rw [hcos, hp1]; ring
        · intro hne
          exfalso; apply hne
          rcases hsgn_cases with h | h
          · exact h
          · rw [hp1, hpos, h] at hratio_shift
            have : ((a : ℝ) / b) * Real.sin δ = 0 := by linarith
            have : (a : ℝ) / b = 0 := (mul_eq_zero.mp this).resolve_right hsinδ
            exact False.elim
              (ha0 (Int.cast_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hb0)))
      · constructor
        · intro h1
          exfalso
          rw [hpn1, hpos, h1] at hratio_shift
          have : ((a : ℝ) / b) * Real.sin δ = 0 := by linarith
          have : (a : ℝ) / b = 0 := (mul_eq_zero.mp this).resolve_right hsinδ
          exact ha0 (Int.cast_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hb0))
        · intro _; rw [hcos, hpn1]; ring
      · constructor
        · intro h1
          exfalso
          rw [hp1, hneg, h1] at hratio_shift
          have : ((a : ℝ) / b) * Real.sin δ = 0 := by linarith
          have : (a : ℝ) / b = 0 := (mul_eq_zero.mp this).resolve_right hsinδ
          exact ha0 (Int.cast_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hb0))
        · intro _; rw [hcos, hp1]; ring
      · constructor
        · intro _; rw [hcos, hpn1]; ring
        · intro hne
          exfalso; apply hne
          rcases hsgn_cases with h | h
          · exact h
          · rw [hpn1, hneg, h] at hratio_shift
            have : ((a : ℝ) / b) * Real.sin δ = 0 := by linarith
            have : (a : ℝ) / b = 0 := (mul_eq_zero.mp this).resolve_right hsinδ
            exact False.elim
              (ha0 (Int.cast_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hb0)))
  obtain ⟨r, hr_eq⟩ := exists_alpha_index hb ha_ne_b θ α_eff hcos_eff
  refine ⟨(θ, r), ⟨hθ_mem, trivial⟩, ?_⟩
  dsimp [crossingPoint]
  rw [← hr_eq]
  have hwrap_shift : oneCircleEnvelope ((a : ℝ) / b) (wrapPeriod b α_eff + (b : ℝ) * θ) =
      oneCircleEnvelope ((a : ℝ) / b) (α_eff + (b : ℝ) * θ) := by
    unfold wrapPeriod
    have h1 : α_eff - (⌊α_eff / (2 * (b : ℝ) * Real.pi)⌋ : ℝ) * (2 * (b : ℝ) * Real.pi) +
        (b : ℝ) * θ = (α_eff + (b : ℝ) * θ) +
        ((-⌊α_eff / (2 * (b : ℝ) * Real.pi)⌋ : ℤ) : ℝ) * (2 * b * Real.pi) := by
      push_cast; ring
    rw [h1, oneCircleEnvelope_periodic_int a hb]
  rw [hwrap_shift]
  by_cases hlt : θ₀ < Real.pi / 2
  · have hθ_eq : θ = θ₀ := min_eq_left (by linarith)
    have hα_eq : α_eff = α := by simp only [α_eff, hlt, ↓reduceIte]
    rw [hα_eq, hθ_eq, hbθ₀]
    rcases le_total 0 δ with hδ0 | hδ0
    · rw [abs_of_nonneg hδ0]
      have : α + δ = t₁ := by dsimp [α, δ]; ring
      rw [this, hw1]
    · rw [abs_of_nonpos hδ0]
      have : α + -δ = t₂ := by dsimp [α, δ]; ring
      rw [this, hw2]
  · have hθ_eq : θ = Real.pi - θ₀ := min_eq_right (by linarith)
    have hα_eq : α_eff = α + (b : ℝ) * Real.pi := by simp only [α_eff, hlt, ↓reduceIte]
    rw [hα_eq, hθ_eq]
    have hshift : (α + (b : ℝ) * Real.pi) + (b : ℝ) * (Real.pi - θ₀) =
        (α - |δ|) + (1 : ℤ) * (2 * b * Real.pi) := by
      have : (b : ℝ) * (Real.pi - θ₀) = (b : ℝ) * Real.pi - |δ| := by linarith [hbθ₀]
      push_cast; linarith
    rw [hshift, oneCircleEnvelope_periodic_int a hb]
    rcases le_total 0 δ with hδ0 | hδ0
    · rw [abs_of_nonneg hδ0]
      have : α - δ = t₂ := by dsimp [α, δ]; ring
      rw [this, hw2]
    · rw [abs_of_nonpos hδ0]
      have : α - -δ = t₁ := by dsimp [α, δ]; ring
      rw [this, hw1]

/-! ### 4. Main Theorem `oneCircleSelfCrossingSet_ncard` (`Theorem 2.1(iii)`) -/

/-- For every rational $m = a/b \notin \{-1, 0, 1\}$ in lowest terms with $b > 0$, the number of
self-crossing points in $\mathbb{R}^2$ of the one-circle envelope on $[0, 2b\pi)$ equals
$(|a| - 1)|a - b|$ if $|m| < 1$ and $(b - 1)|a - b|$ if $|m| > 1$. -/
theorem oneCircleSelfCrossingSet_ncard {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (ha0 : a ≠ 0)
    (hm1 : (a : ℝ) / b ≠ 1) (hmn1 : (a : ℝ) / b ≠ -1) :
    {w : ℝ × ℝ | ∃ t₁ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
      ∃ t₂ ∈ Set.Ico (0 : ℝ) (2 * (b : ℝ) * Real.pi),
        t₁ ≠ t₂ ∧ oneCircleEnvelope ((a : ℝ) / b) t₁ = w ∧
          oneCircleEnvelope ((a : ℝ) / b) t₂ = w}.ncard =
      oneCircleSelfCrossingCount a b := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have ha_ne_b : a ≠ (b : ℤ) := by
    intro h; apply hm1; rw [h, Int.cast_natCast, div_self hb0]
  have ha_ne_negb : a ≠ -(b : ℤ) := by
    intro h; apply hmn1; rw [h, Int.cast_neg, Int.cast_natCast, neg_div, div_self hb0]
  by_cases hb1 : b = 1
  · subst hb1
    exact oneCircleSelfCrossingSet_ncard_of_denom_one ha0 (by simpa using ha_ne_b)
      (by simpa using ha_ne_negb)
  by_cases ha1 : a.natAbs = 1
  · exact oneCircleSelfCrossingSet_ncard_of_num_abs_one (by omega) ha1
  have ha_ge2 : 2 ≤ a.natAbs := by
    have : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
    omega
  have hb_ge2 : 2 ≤ b := by omega
  have hab_ne : a.natAbs ≠ b := by
    intro heq
    have : Nat.Coprime b b := by simpa [heq] using hcop
    rw [Nat.coprime_self] at this
    omega
  have hp2 : 2 ≤ min a.natAbs b := le_min ha_ge2 hb_ge2
  have hpq : min a.natAbs b < max a.natAbs b := by
    rcases lt_or_gt_of_ne hab_ne with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
  have hcop_pq : Nat.Coprime (min a.natAbs b) (max a.natAbs b) := by
    rcases le_total a.natAbs b with h | h
    · rw [min_eq_left h, max_eq_right h]; exact hcop
    · rw [min_eq_right h, max_eq_left h]; exact hcop.symm
  have hcount_pq : oneCircleSelfCrossingCount a b = (min a.natAbs b - 1) * Int.natAbs (a - b) := by
    rw [oneCircleSelfCrossingCount_def]
    split_ifs with hlt
    · rw [min_eq_left (le_of_lt hlt)]
    · rw [min_eq_right (not_lt.mp hlt)]
  change (crossingSet a b).ncard = oneCircleSelfCrossingCount a b
  rw [hcount_pq, ← Set.ncard_congr (fun xr _ ↦ crossingPoint a b xr)
    (crossingPoint_mapsTo hb ha0 ha_ne_b ha_ne_negb)
    (fun xr₁ xr₂ hxr₁ hxr₂ heq ↦ crossingPoint_injOn hb hcop ha0 ha_ne_b ha_ne_negb hxr₁ hxr₂ heq)
    (fun w hw ↦ let ⟨xr, hxr, heq⟩ :=
      crossingPoint_surjOn hb hcop ha0 ha_ne_b ha_ne_negb hpq w hw; ⟨xr, hxr, heq⟩)]
  have hhalf : (halfAngleSet (min a.natAbs b) (max a.natAbs b)).ncard = min a.natAbs b - 1 :=
    oneCircle_halfAngleRoots_ncard hp2 hpq hcop_pq
  rw [Set.ncard_prod, hhalf, Set.ncard_univ, Nat.card_fin]

/-! ### 5. Concrete instantiation for Figure 1 (center/right, `m = 5/4`) -/

/-- The one-circle envelope for $m = 5/4$ has $1$ simple cusp and $3$ self-crossings on
$[0, 8\pi)$, and all $3$ self-crossings lie on the horizontal axis of symmetry $y = 0$. -/
theorem figure1_m5over4_cusps_and_crossings :
    {t ∈ Set.Ico (0 : ℝ) (2 * ((4 : ℕ) : ℝ) * Real.pi) |
      deriv (oneCircleEnvelopeX ((5 : ℤ) / (4 : ℕ))) t = 0 ∧
        deriv (oneCircleEnvelopeY ((5 : ℤ) / (4 : ℕ))) t = 0}.ncard = 1 ∧
    (∀ t : ℝ, deriv (oneCircleEnvelopeX ((5 : ℤ) / (4 : ℕ))) t = 0 ∧
      deriv (oneCircleEnvelopeY ((5 : ℤ) / (4 : ℕ))) t = 0 →
      higherCuspDet (oneCircleEnvelopeX ((5 : ℤ) / (4 : ℕ)))
        (oneCircleEnvelopeY ((5 : ℤ) / (4 : ℕ))) t ≠ 0) ∧
    {w : ℝ × ℝ | ∃ t₁ ∈ Set.Ico (0 : ℝ) (2 * ((4 : ℕ) : ℝ) * Real.pi),
      ∃ t₂ ∈ Set.Ico (0 : ℝ) (2 * ((4 : ℕ) : ℝ) * Real.pi),
        t₁ ≠ t₂ ∧ oneCircleEnvelope ((5 : ℤ) / (4 : ℕ)) t₁ = w ∧
          oneCircleEnvelope ((5 : ℤ) / (4 : ℕ)) t₂ = w}.ncard = 3 ∧
    (∀ w : ℝ × ℝ, (∃ t₁ ∈ Set.Ico (0 : ℝ) (2 * ((4 : ℕ) : ℝ) * Real.pi),
      ∃ t₂ ∈ Set.Ico (0 : ℝ) (2 * ((4 : ℕ) : ℝ) * Real.pi),
        t₁ ≠ t₂ ∧ oneCircleEnvelope ((5 : ℤ) / (4 : ℕ)) t₁ = w ∧
          oneCircleEnvelope ((5 : ℤ) / (4 : ℕ)) t₂ = w) → w.2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using oneCircleCuspTimes_ncard (a := 5) (b := 4) (by decide) (by decide) (by decide)
      (by decide)
  · intro t ht
    exact (oneCircleEnvelope_cusps_simple (by norm_num) (by norm_num) (by norm_num) ht).1
  · have h := oneCircleSelfCrossingSet_ncard (a := 5) (b := 4) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num)
    simpa [oneCircleSelfCrossingCount_def] using h
  · rintro ⟨x, y⟩ ⟨t₁, ht₁, t₂, ht₂, hne, hw1, hw2⟩
    dsimp only
    obtain ⟨_, hcases⟩ := (oneCircleEnvelope_eq_iff_midpoint (a := 5) (b := 4)
      (by decide) (by decide) (by decide) (by decide) ht₁ ht₂ hne).mp (hw1.trans hw2.symm)
    set α : ℝ := (t₁ + t₂) / 2
    set δ : ℝ := (t₁ - t₂) / 2
    have ht₁' : t₁ < 8 * Real.pi := by
      have : 2 * ((4 : ℕ) : ℝ) * Real.pi = 8 * Real.pi := by norm_num
      linarith [ht₁.2]
    have ht₂' : t₂ < 8 * Real.pi := by
      have : 2 * ((4 : ℕ) : ℝ) * Real.pi = 8 * Real.pi := by norm_num
      linarith [ht₂.2]
    have hα_bounds : 0 < α ∧ α < 8 * Real.pi := by
      have hne_sum : 0 < t₁ + t₂ := by
        by_contra hle
        have : t₁ = 0 ∧ t₂ = 0 := ⟨by linarith [ht₁.1, ht₂.1], by linarith [ht₁.1, ht₂.1]⟩
        exact hne (this.1.trans this.2.symm)
      dsimp [α]
      exact ⟨by linarith [hne_sum], by linarith [ht₁', ht₂']⟩
    have hα_4pi : α = 4 * Real.pi := by
      rcases hcases with ⟨_, hcos⟩ | ⟨_, hcos⟩
      · have hm1 : (((5 : ℤ) : ℝ) / (4 : ℕ) - 1) * α = α / 4 := by norm_num; ring
        rw [hm1, cos_eq_neg_one_iff_int] at hcos
        obtain ⟨k, hk⟩ := hcos
        have hα_eq : α = ((2 * k + 1 : ℤ) : ℝ) * (4 * Real.pi) := by push_cast at hk ⊢; linarith
        have hk_gt : (-1 : ℝ) < 2 * (k : ℝ) + 1 := by
          have : (0 : ℝ) < ((2 * k + 1 : ℤ) : ℝ) * (4 * Real.pi) := by linarith [hα_bounds.1]
          push_cast at this; nlinarith [Real.pi_pos]
        have hk_lt : 2 * (k : ℝ) + 1 < 2 := by
          have : ((2 * k + 1 : ℤ) : ℝ) * (4 * Real.pi) < 2 * (4 * Real.pi) := by
            linarith [hα_bounds.2]
          push_cast at this; nlinarith [Real.pi_pos]
        have hk0 : k = 0 := by
          have h1' : ((-1 : ℤ) : ℝ) < ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
          have h2' : ((2 * k + 1 : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
          have h1 : (-1 : ℤ) < 2 * k + 1 := Int.cast_lt.mp h1'
          have h2 : 2 * k + 1 < (2 : ℤ) := Int.cast_lt.mp h2'
          omega
        rw [hα_eq, hk0]; norm_num
      · have hm1 : (((5 : ℤ) : ℝ) / (4 : ℕ) - 1) * α = α / 4 := by norm_num; ring
        rw [hm1, Real.cos_eq_one_iff] at hcos
        obtain ⟨k, hk⟩ := hcos
        have hα_eq : α = ((2 * k : ℤ) : ℝ) * (4 * Real.pi) := by push_cast at hk ⊢; linarith
        have h8pi : 0 < 8 * Real.pi := mul_pos (by norm_num) Real.pi_pos
        have hk_gt : 0 < k := Int.cast_pos.mp (by
          have hmul : (0 : ℝ) < (k : ℝ) * (8 * Real.pi) := by
            have h' : (0 : ℝ) < ((2 * k : ℤ) : ℝ) * (4 * Real.pi) := by linarith [hα_bounds.1]
            push_cast at h'; linarith
          exact pos_of_mul_pos_left hmul (le_of_lt h8pi))
        have hk_lt : k < 1 := Int.cast_lt.mp (by
          have hmul : (k : ℝ) * (8 * Real.pi) < ((1 : ℤ) : ℝ) * (8 * Real.pi) := by
            have h' : ((2 * k : ℤ) : ℝ) * (4 * Real.pi) < 2 * (4 * Real.pi) := by
              linarith [hα_bounds.2]
            push_cast at h'
            linarith [h', show (k : ℝ) * (8 * Real.pi) = 2 * (k : ℝ) * (4 * Real.pi) by ring,
              show ((1 : ℤ) : ℝ) * (8 * Real.pi) = 2 * (4 * Real.pi) by ring]
          exact lt_of_mul_lt_mul_right hmul (le_of_lt h8pi))
        omega
    have hy1 := (Prod.mk.inj hw1).2
    have hy2 := (Prod.mk.inj hw2).2
    simp only [oneCircleEnvelopeY_apply] at hy1 hy2
    have ht1_eq : t₁ = 4 * Real.pi + δ := by dsimp [α, δ] at hα_4pi ⊢; linarith
    have ht2_eq : t₂ = 4 * Real.pi - δ := by dsimp [α, δ] at hα_4pi ⊢; linarith
    have hsin_t1 : Real.sin t₁ = Real.sin δ := by
      rw [ht1_eq, show 4 * Real.pi + δ = δ + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi]
    have hsin_t2 : Real.sin t₂ = -Real.sin δ := by
      rw [ht2_eq, show 4 * Real.pi - δ = -δ + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    have hsin_mt2 : Real.sin ((((5 : ℤ) : ℝ) / (4 : ℕ)) * t₂) =
        -Real.sin ((((5 : ℤ) : ℝ) / (4 : ℕ)) * t₁) := by
      have hsum : (((5 : ℤ) : ℝ) / (4 : ℕ)) * t₁ + (((5 : ℤ) : ℝ) / (4 : ℕ)) * t₂ =
          (5 : ℤ) * (2 * Real.pi) := by
        rw [ht1_eq, ht2_eq]; norm_num; ring
      have heq : (((5 : ℤ) : ℝ) / (4 : ℕ)) * t₂ =
          -((((5 : ℤ) : ℝ) / (4 : ℕ)) * t₁) + (5 : ℤ) * (2 * Real.pi) := by linarith
      rw [heq, Real.sin_add_int_mul_two_pi, Real.sin_neg]
    have hy_neg : y = -y := by
      conv_lhs => rw [← hy2]
      conv_rhs => rw [← hy1]
      rw [hsin_t1, hsin_t2, hsin_mt2]
      ring
    linarith

end

end Papers.arxiv_2506_16547
