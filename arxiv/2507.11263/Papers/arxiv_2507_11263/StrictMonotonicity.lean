module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Taylor, Jiesen Wang, "Strategic
   Customer Behavior in an M/M/1 Feedback Queue with General Payoffs", arXiv:2507.11263,
   https://arxiv.org/abs/2507.11263. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2507_11263.StochasticDominance

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict Monotonicity, Equilibrium Uniqueness, and Reneging Payoff Comparison

Geometric decay bounds, strict interval monotonicity, equilibrium uniqueness, and payoff comparison
between the $N$-case and $R$-case for Taylor and Wang, *Strategic Customer Behavior in an M/M/1
Feedback Queue with General Payoffs* (`arXiv:2507.11263`), Sections 3–4:

1. **Geometric decay and strict interval uniqueness** (`feedbackGammaEntryN_le_pow`,
   `feedbackGammaEntryR_le_pow`, `strictAntiOn_feedbackGammaEntryN_Icc`,
   `strictAntiOn_feedbackGammaEntryR_Icc`, `existsUnique_feedbackPayoffN_eq_zero`,
   `existsUnique_feedbackPayoffR_eq_zero`): proves $(\mu / (\mu + \alpha))^i$ decay and strict
   decrease on $[m, m + 1]$ ($m \ge 1$), establishing the uniqueness lemma of Section 3 and its
   $R$-case counterpart.
2. **Payoff comparison between $N$-case and $R$-case** (`feedbackPayoffN_le_feedbackPayoffR`,
   `feedbackPayoffR_eq_feedbackPayoffN_of_natCast`): proves Lemma `\ref{lemma:ECompareZ}`, showing
   $\widehat{z}_{j,j}^{(\lfloor x \rfloor + 1, x)}(\alpha) \ge z_{j,j}^{(x)}(\alpha)$ for all
   $1 \le j \le \lfloor x \rfloor + 1$ and equality at integer $x = m$ for $1 \le j \le m$.

## Main declarations

- `Papers.arxiv_2507_11263.feedbackGammaEntryN_le_pow`,
  `Papers.arxiv_2507_11263.feedbackGammaEntryR_le_pow`,
  `Papers.arxiv_2507_11263.strictAntiOn_feedbackGammaEntryN_Icc`,
  `Papers.arxiv_2507_11263.strictAntiOn_feedbackGammaEntryR_Icc`,
  `Papers.arxiv_2507_11263.existsUnique_feedbackPayoffN_eq_zero`,
  `Papers.arxiv_2507_11263.existsUnique_feedbackPayoffR_eq_zero`.
- `Papers.arxiv_2507_11263.feedbackGammaNWith_le_feedbackGammaRWith`,
  `Papers.arxiv_2507_11263.feedbackPayoffN_le_feedbackPayoffR`,
  `Papers.arxiv_2507_11263.feedbackGammaRWith_natCast_eq_feedbackGammaNWith`,
  `Papers.arxiv_2507_11263.feedbackPayoffR_eq_feedbackPayoffN_of_natCast`.

## Source correspondence

- Section 3: uniqueness lemma (lines 340–352).
- Section 4: Lemma `\label{lemma:ECompareZ}` (lines 413–460).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2507_11263

/-! ### 1. Geometric Upper Bound, Strict $[m, m + 1]$ Decrease, and Equilibrium Uniqueness -/

section GeometricDecayAndUniqueness

lemma feedbackJoinProb_add_two_zero_of_mem_Icc {m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (m : ℝ) (m + 1 : ℝ)) :
    feedbackJoinProb x (((m + 1 : ℕ) : ℤ) + 1) = 0 := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · have hx0 : 0 ≤ x := (Nat.cast_nonneg m).trans hx.1
    have hcut : feedbackCutoff x = m + 1 := by
      rw [feedbackCutoff_def]
      exact congrArg (· + 1) ((Nat.floor_eq_iff hx0).mpr ⟨hx.1, by exact_mod_cast hlt⟩)
    exact feedbackJoinProb_add_one_eq_zero_of_le hx0 hcut.le
  · rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, feedbackJoinProb_natCast_eq]
    simp

private lemma feedbackJoinProb_succ_eq_sub_on_Icc {m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (m : ℝ) (m + 1 : ℝ)) :
    feedbackJoinProb x ((m : ℤ) + 1) = x - (m : ℝ) := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · have hfl : ⌊x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨hx.1, by exact_mod_cast hlt⟩
    simpa [hfl] using feedbackJoinProb_floor_add_one x
  · rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, feedbackJoinProb_natCast_eq]
    have hle : (m : ℤ) + 1 ≤ ((m + 1 : ℕ) : ℤ) := by omega
    simp only [hle, ↓reduceIte]
    push_cast; ring

/-- Geometric decay upper bound for `feedbackGammaNWith`: every entry at queue position $i$ is at
most $(\mu / (\mu + \alpha))^i$. -/
lemma feedbackGammaNWith_le_pow {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    feedbackGammaNWith M lam mu q alpha x s ≤ (mu / (mu + alpha)) ^ s.pos := by
  let r : ℝ := mu / (mu + alpha)
  have hmuα : 0 < mu + alpha := by linarith
  have hr_nn : 0 ≤ r := div_nonneg hmu.le hmuα.le
  have hr_le : r ≤ 1 := (div_le_one hmuα).mpr (by linarith)
  have hr_id : (mu + alpha) * r = mu := mul_div_cancel₀ mu hmuα.ne'
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  let u : FeedbackTransient M → ℝ := fun t ↦ r ^ t.pos
  let w : FeedbackTransient M → ℝ := u - feedbackGammaNWith M lam mu q alpha x
  have hmul : ∀ t : FeedbackTransient M,
      0 ≤ (((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x) *ᵥ w) t := by
    intro t
    have hden_pos : 0 < lam + mu + alpha := by linarith
    have hexact : (((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x) *ᵥ w) t =
        u t - (∑ s', feedbackTransProbNWith M lam mu q alpha x t s' * u s') -
          feedbackExitRewardVec lam mu q alpha M t := by
      change (((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x) *ᵥ
          (u - feedbackGammaNWith M lam mu q alpha x)) t = _
      rw [Matrix.mulVec_sub, feedbackGammaNWith_poisson hlam hmu hq0 hq1 hα hjoin, Pi.sub_apply,
        Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
    rw [hexact, sum_feedbackTransProbNWith_mul lam mu q alpha x hjoin u t,
      feedbackExitRewardVec_apply]
    have harr_eq : feedbackJoinProb x (t.total + 1 : ℤ) *
        (if h : t.total < M then
          u ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
        (1 - feedbackJoinProb x (t.total + 1 : ℤ)) * u t = u t := by
      by_cases hlt : t.total < M
      · rw [dite_eq_left_of_eq_true (eq_true hlt)]; dsimp [u]; ring
      · have htot : t.total = M := le_antisymm t.total_le (not_lt.mp hlt)
        have hj0 : feedbackJoinProb x (t.total + 1 : ℤ) = 0 := by simpa [htot] using hjoin
        rw [hj0, zero_mul, zero_add, sub_zero, one_mul]
    rw [harr_eq]
    by_cases ht1 : t.pos = 1
    · simp only [eq_true ht1, ↓reduceIte, ↓reduceDIte]
      have hu1 : u t = r := by simp [u, ht1]
      have hutot : u ⟨t.total, t.total, t.pos_ge.trans t.pos_le, le_rfl, t.total_le⟩ ≤ 1 :=
        pow_le_one₀ hr_nn hr_le
      rw [hu1]
      have hnum : 0 ≤ r * (lam + mu + alpha) -
          (lam * r + mu * (1 - q) *
            u ⟨t.total, t.total, t.pos_ge.trans t.pos_le, le_rfl, t.total_le⟩ + mu * q) := by
        nlinarith [hr_id, mul_nonneg hmu.le hq', hutot]
      have hdiv : (r * (lam + mu + alpha) -
          (lam * r + mu * (1 - q) *
            u ⟨t.total, t.total, t.pos_ge.trans t.pos_le, le_rfl, t.total_le⟩ + mu * q)) /
          (lam + mu + alpha) =
          r - (lam * r + mu * (1 - q) *
            u ⟨t.total, t.total, t.pos_ge.trans t.pos_le, le_rfl, t.total_le⟩) /
            (lam + mu + alpha) - mu * q / (lam + mu + alpha) := by
        field_simp [hden_pos.ne']; ring
      rw [← hdiv]
      exact div_nonneg hnum hden_pos.le
    · simp only [eq_false ht1, ↓reduceIte, ↓reduceDIte, sub_zero]
      have hp_pred : u t = r * r ^ (t.pos - 1) := by
        dsimp [u]
        conv_lhs => rw [show t.pos = (t.pos - 1) + 1 by have := t.pos_ge; omega, pow_succ']
      rw [hp_pred]
      dsimp only [u]
      have hzero : r * r ^ (t.pos - 1) -
          (lam * (r * r ^ (t.pos - 1)) +
            (mu * q * r ^ (t.pos - 1) + mu * (1 - q) * r ^ (t.pos - 1))) /
          (lam + mu + alpha) = 0 := by
        field_simp [hden_pos.ne']
        linear_combination (r ^ (t.pos - 1)) * hr_id
      linarith
  have hu_inv := isUnit_one_sub_feedbackTransProbNWith hlam hmu hq0 hq1 hα hjoin
  have hw_eq : w s = ((((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x)⁻¹ *ᵥ
      (((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x) *ᵥ w)) s) := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_inv), Matrix.one_mulVec]
  have hw_nn : 0 ≤ w s := by
    rw [hw_eq, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg
      (inv_one_sub_feedbackTransProbNWith_nonneg hlam hmu hq0 hq1 hα hjoin s t) (hmul t)
  dsimp [w, u] at hw_nn
  linarith

/-- Geometric decay upper bound for `feedbackGammaEntryN`:
$\mathbb{E}[e^{-\alpha W_{i,j}^{(x)}}] \le (\mu / (\mu + \alpha))^i$ for $1 \le i \le j$. -/
theorem feedbackGammaEntryN_le_pow {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    feedbackGammaEntryN lam mu q alpha x i j ≤ (mu / (mu + alpha)) ^ i := by
  rw [feedbackGammaEntryN_def, dite_eq_left_of_eq_true (eq_true ⟨hi, hij⟩)]
  exact feedbackGammaNWith_le_pow hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx (le_max_left _ j)) _

/-- Geometric decay upper bound for `feedbackGammaRWith`: every entry at queue position $i$ is at
most $(\mu / (\mu + \alpha))^i$. -/
lemma feedbackGammaRWith_le_pow {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    feedbackGammaRWith M lam mu q alpha x s ≤ (mu / (mu + alpha)) ^ s.pos := by
  let r : ℝ := mu / (mu + alpha)
  have hmuα : 0 < mu + alpha := by linarith
  have hr_nn : 0 ≤ r := div_nonneg hmu.le hmuα.le
  have hr_le : r ≤ 1 := (div_le_one hmuα).mpr (by linarith)
  have hr_id : (mu + alpha) * r = mu := mul_div_cancel₀ mu hmuα.ne'
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  let u : FeedbackTransient M → ℝ := fun t ↦ r ^ t.pos
  let w : FeedbackTransient M → ℝ := u - feedbackGammaRWith M lam mu q alpha x
  have hmul : ∀ t : FeedbackTransient M,
      0 ≤ (((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x) *ᵥ w) t := by
    intro t
    have hden_pos : 0 < lam + mu + alpha := by linarith
    have hexact : (((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x) *ᵥ w) t =
        u t - (∑ s', feedbackTransProbRWith M lam mu q alpha x t s' * u s') -
          feedbackExitRewardVec lam mu q alpha M t := by
      change (((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x) *ᵥ
          (u - feedbackGammaRWith M lam mu q alpha x)) t = _
      rw [Matrix.mulVec_sub, feedbackGammaRWith_poisson hlam hmu hq0 hq1 hα hjoin, Pi.sub_apply,
        Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
    rw [hexact, sum_feedbackTransProbRWith_mul lam mu q alpha x hjoin u t,
      feedbackExitRewardVec_apply]
    have harr_eq : feedbackJoinProb x (t.total + 1 : ℤ) *
        (if h : t.total < M then
          u ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
        (1 - feedbackJoinProb x (t.total + 1 : ℤ)) * u t = u t := by
      by_cases hlt : t.total < M
      · rw [dite_eq_left_of_eq_true (eq_true hlt)]; dsimp [u]; ring
      · have htot : t.total = M := le_antisymm t.total_le (not_lt.mp hlt)
        have hj0 : feedbackJoinProb x (t.total + 1 : ℤ) = 0 := by simpa [htot] using hjoin
        rw [hj0, zero_mul, zero_add, sub_zero, one_mul]
    rw [harr_eq]
    by_cases ht1 : t.pos = 1
    · simp only [eq_true ht1, ↓reduceIte, ↓reduceDIte]
      have hu1 : u t = r := by simp [u, ht1]
      have hutot : u ⟨t.total, t.total, t.pos_ge.trans t.pos_le, le_rfl, t.total_le⟩ ≤ 1 :=
        pow_le_one₀ hr_nn hr_le
      rw [hu1]
      have hnum : 0 ≤ r * (lam + mu + alpha) -
          (lam * r + mu * (1 - q) *
            u ⟨t.total, t.total, t.pos_ge.trans t.pos_le, le_rfl, t.total_le⟩ + mu * q) := by
        nlinarith [hr_id, mul_nonneg hmu.le hq', hutot]
      have hdiv : (r * (lam + mu + alpha) -
          (lam * r + mu * (1 - q) *
            u ⟨t.total, t.total, t.pos_ge.trans t.pos_le, le_rfl, t.total_le⟩ + mu * q)) /
          (lam + mu + alpha) =
          r - (lam * r + mu * (1 - q) *
            u ⟨t.total, t.total, t.pos_ge.trans t.pos_le, le_rfl, t.total_le⟩) /
            (lam + mu + alpha) - mu * q / (lam + mu + alpha) := by
        field_simp [hden_pos.ne']; ring
      rw [← hdiv]
      exact div_nonneg hnum hden_pos.le
    · simp only [eq_false ht1, ↓reduceIte, ↓reduceDIte, sub_zero]
      have hp_pred : u t = r * r ^ (t.pos - 1) := by
        dsimp [u]
        conv_lhs => rw [show t.pos = (t.pos - 1) + 1 by have := t.pos_ge; omega, pow_succ']
      rw [hp_pred]
      dsimp only [u]
      have hzero : r * r ^ (t.pos - 1) -
          (lam * (r * r ^ (t.pos - 1)) +
            (mu * (q + (1 - q) * (1 - feedbackJoinProb x (t.total : ℤ))) * r ^ (t.pos - 1) +
              mu * (1 - q) * feedbackJoinProb x (t.total : ℤ) * r ^ (t.pos - 1))) /
          (lam + mu + alpha) = 0 := by
        field_simp [hden_pos.ne']
        linear_combination (r ^ (t.pos - 1)) * hr_id
      linarith
  have hu_inv := isUnit_one_sub_feedbackTransProbRWith hlam hmu hq0 hq1 hα hjoin
  have hw_eq : w s = ((((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x)⁻¹ *ᵥ
      (((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x) *ᵥ w)) s) := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_inv), Matrix.one_mulVec]
  have hw_nn : 0 ≤ w s := by
    rw [hw_eq, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg
      (inv_one_sub_feedbackTransProbRWith_nonneg hlam hmu hq0 hq1 hα hjoin s t) (hmul t)
  dsimp [w, u] at hw_nn
  linarith

/-- Geometric decay upper bound for `feedbackGammaEntryR`:
$\mathbb{E}[e^{-\alpha \widehat{W}_{i,j}^{(M, x)}}] \le (\mu / (\mu + \alpha))^i$ for
$1 \le i \le j \le M$. -/
theorem feedbackGammaEntryR_le_pow {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjM : j ≤ M) :
    feedbackGammaEntryR lam mu q alpha x M i j ≤ (mu / (mu + alpha)) ^ i := by
  rw [feedbackGammaEntryR_def, dite_eq_left_of_eq_true (eq_true ⟨hi, hij, hjM⟩)]
  exact feedbackGammaRWith_le_pow hlam hmu hq0 hq1 hα hjoin _

/-- Every diagonal entry of `feedbackGammaNWith` is strictly positive when $\mu > 0, q > 0$. -/
private lemma feedbackGammaNWith_diag_pos {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    0 < feedbackGammaNWith M lam mu q alpha x ⟨k, k, hk1, le_rfl, hkM⟩ := by
  have hden_pos : 0 < lam + mu + alpha := by linarith
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      let s11 : FeedbackTransient M := ⟨1, 1, le_rfl, le_rfl, hkM⟩
      have hfs := feedbackGammaNWith_firstStep hlam hmu hq0 hq1 hα hjoin s11
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at hfs
      have harr_nn : 0 ≤ lam * (feedbackJoinProb x (s11.total + 1 : ℤ) *
          (if h : s11.total < M then feedbackGammaNWith M lam mu q alpha x
            ⟨s11.pos, s11.total + 1, s11.pos_ge, s11.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
          (1 - feedbackJoinProb x (s11.total + 1 : ℤ)) *
            feedbackGammaNWith M lam mu q alpha x s11) := by
        refine mul_nonneg hlam (add_nonneg (mul_nonneg (feedbackJoinProb_nonneg _ _) ?_)
          (mul_nonneg (sub_nonneg.mpr (feedbackJoinProb_le_one _ _))
            (feedbackGammaNWith_nonneg hlam hmu hq0 hq1 hα hjoin _)))
        split_ifs
        · exact feedbackGammaNWith_nonneg hlam hmu hq0 hq1 hα hjoin _
        · exact le_rfl
      have hwrap_nn : 0 ≤ mu * (1 - q) * feedbackGammaNWith M lam mu q alpha x
          ⟨s11.total, s11.total, s11.pos_ge.trans s11.pos_le, le_rfl, s11.total_le⟩ :=
        mul_nonneg (mul_nonneg hmu.le hq')
          (feedbackGammaNWith_nonneg hlam hmu hq0 hq1 hα hjoin _)
      exact pos_of_mul_pos_right (by linarith [mul_pos hmu hq0, hfs]) hden_pos.le
    | succ k =>
      have hprev := ih (by omega) (by omega)
      let sk : FeedbackTransient M := ⟨k + 2, k + 2, by omega, le_rfl, hkM⟩
      have hfs := feedbackGammaNWith_firstStep hlam hmu hq0 hq1 hα hjoin sk
      have hne1 : sk.pos ≠ 1 := by dsimp [sk]; omega
      rw [dite_eq_right_of_eq_false (eq_false hne1)] at hfs
      have harr_nn : 0 ≤ lam * (feedbackJoinProb x (sk.total + 1 : ℤ) *
          (if h : sk.total < M then feedbackGammaNWith M lam mu q alpha x
            ⟨sk.pos, sk.total + 1, sk.pos_ge, sk.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
          (1 - feedbackJoinProb x (sk.total + 1 : ℤ)) *
            feedbackGammaNWith M lam mu q alpha x sk) := by
        refine mul_nonneg hlam (add_nonneg (mul_nonneg (feedbackJoinProb_nonneg _ _) ?_)
          (mul_nonneg (sub_nonneg.mpr (feedbackJoinProb_le_one _ _))
            (feedbackGammaNWith_nonneg hlam hmu hq0 hq1 hα hjoin _)))
        split_ifs
        · exact feedbackGammaNWith_nonneg hlam hmu hq0 hq1 hα hjoin _
        · exact le_rfl
      have hsvc2_nn : 0 ≤ mu * (1 - q) * feedbackGammaNWith M lam mu q alpha x
          ⟨sk.pos - 1, sk.total, by have := sk.pos_ge; omega, by have := sk.pos_le; omega,
            sk.total_le⟩ :=
        mul_nonneg (mul_nonneg hmu.le hq')
          (feedbackGammaNWith_nonneg hlam hmu hq0 hq1 hα hjoin _)
      have hcast : (⟨sk.pos - 1, sk.total - 1, by have := sk.pos_ge; omega,
          by have := sk.pos_le; omega, by have := sk.total_le; omega⟩ : FeedbackTransient M) =
          ⟨k + 1, k + 1, by omega, le_rfl, by omega⟩ := rfl
      rw [hcast] at hfs
      exact pos_of_mul_pos_right
        (by nlinarith [mul_pos (mul_pos hmu hq0) hprev, hfs]) hden_pos.le

/-- Every diagonal entry of `feedbackGammaRWith` is strictly positive when $\mu > 0, q > 0$. -/
private lemma feedbackGammaRWith_diag_pos {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    0 < feedbackGammaRWith M lam mu q alpha x ⟨k, k, hk1, le_rfl, hkM⟩ := by
  have hden_pos : 0 < lam + mu + alpha := by linarith
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      let s11 : FeedbackTransient M := ⟨1, 1, le_rfl, le_rfl, hkM⟩
      have hfs := feedbackGammaRWith_firstStep hlam hmu hq0 hq1 hα hjoin s11
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at hfs
      have harr_nn : 0 ≤ lam * (feedbackJoinProb x (s11.total + 1 : ℤ) *
          (if h : s11.total < M then feedbackGammaRWith M lam mu q alpha x
            ⟨s11.pos, s11.total + 1, s11.pos_ge, s11.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
          (1 - feedbackJoinProb x (s11.total + 1 : ℤ)) *
            feedbackGammaRWith M lam mu q alpha x s11) := by
        refine mul_nonneg hlam (add_nonneg (mul_nonneg (feedbackJoinProb_nonneg _ _) ?_)
          (mul_nonneg (sub_nonneg.mpr (feedbackJoinProb_le_one _ _))
            (feedbackGammaRWith_nonneg hlam hmu hq0 hq1 hα hjoin _)))
        split_ifs
        · exact feedbackGammaRWith_nonneg hlam hmu hq0 hq1 hα hjoin _
        · exact le_rfl
      have hwrap_nn : 0 ≤ mu * (1 - q) * feedbackGammaRWith M lam mu q alpha x
          ⟨s11.total, s11.total, s11.pos_ge.trans s11.pos_le, le_rfl, s11.total_le⟩ :=
        mul_nonneg (mul_nonneg hmu.le hq')
          (feedbackGammaRWith_nonneg hlam hmu hq0 hq1 hα hjoin _)
      exact pos_of_mul_pos_right (by linarith [mul_pos hmu hq0, hfs]) hden_pos.le
    | succ k =>
      have hprev := ih (by omega) (by omega)
      let sk : FeedbackTransient M := ⟨k + 2, k + 2, by omega, le_rfl, hkM⟩
      have hfs := feedbackGammaRWith_firstStep hlam hmu hq0 hq1 hα hjoin sk
      have hne1 : sk.pos ≠ 1 := by dsimp [sk]; omega
      rw [dite_eq_right_of_eq_false (eq_false hne1)] at hfs
      have harr_nn : 0 ≤ lam * (feedbackJoinProb x (sk.total + 1 : ℤ) *
          (if h : sk.total < M then feedbackGammaRWith M lam mu q alpha x
            ⟨sk.pos, sk.total + 1, sk.pos_ge, sk.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
          (1 - feedbackJoinProb x (sk.total + 1 : ℤ)) *
            feedbackGammaRWith M lam mu q alpha x sk) := by
        refine mul_nonneg hlam (add_nonneg (mul_nonneg (feedbackJoinProb_nonneg _ _) ?_)
          (mul_nonneg (sub_nonneg.mpr (feedbackJoinProb_le_one _ _))
            (feedbackGammaRWith_nonneg hlam hmu hq0 hq1 hα hjoin _)))
        split_ifs
        · exact feedbackGammaRWith_nonneg hlam hmu hq0 hq1 hα hjoin _
        · exact le_rfl
      have hr0 : 0 ≤ feedbackJoinProb x (sk.total : ℤ) := feedbackJoinProb_nonneg x _
      have hr1 : feedbackJoinProb x (sk.total : ℤ) ≤ 1 := feedbackJoinProb_le_one x _
      have hsvc2_nn : 0 ≤ mu * (1 - q) * feedbackJoinProb x (sk.total : ℤ) *
          feedbackGammaRWith M lam mu q alpha x
            ⟨sk.pos - 1, sk.total, by have := sk.pos_ge; omega, by have := sk.pos_le; omega,
              sk.total_le⟩ :=
        mul_nonneg (mul_nonneg (mul_nonneg hmu.le hq') hr0)
          (feedbackGammaRWith_nonneg hlam hmu hq0 hq1 hα hjoin _)
      have hc1_pos : 0 < mu * (q + (1 - q) * (1 - feedbackJoinProb x (sk.total : ℤ))) :=
        mul_pos hmu (add_pos_of_pos_of_nonneg hq0 (mul_nonneg hq' (sub_nonneg.mpr hr1)))
      have hcast : (⟨sk.pos - 1, sk.total - 1, by have := sk.pos_ge; omega,
          by have := sk.pos_le; omega, by have := sk.total_le; omega⟩ : FeedbackTransient M) =
          ⟨k + 1, k + 1, by omega, le_rfl, by omega⟩ := rfl
      rw [hcast] at hfs
      exact pos_of_mul_pos_right (by nlinarith [mul_pos hc1_pos hprev, hfs]) hden_pos.le

private lemma feedbackGammaNWith_one_succ_lt_one {m : ℕ} (hm : 1 ≤ m)
    {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha)
    (hjoin : feedbackJoinProb x (((m + 1 : ℕ) : ℤ) + 1) = 0) :
    feedbackGammaNWith (m + 1) lam mu q alpha x ⟨1, m + 1, le_rfl, by omega, le_rfl⟩ <
      feedbackGammaNWith (m + 1) lam mu q alpha x ⟨1, m, le_rfl, hm, Nat.le_succ m⟩ := by
  let M := m + 1
  let s_m : FeedbackTransient M := ⟨1, m, le_rfl, hm, Nat.le_succ m⟩
  let s_m1 : FeedbackTransient M := ⟨1, m + 1, le_rfl, by omega, le_rfl⟩
  let d_m : FeedbackTransient M := ⟨m, m, hm, le_rfl, Nat.le_succ m⟩
  let d_m1 : FeedbackTransient M := ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩
  by_contra hnot_lt
  have heq_1 : feedbackGammaNWith M lam mu q alpha x s_m1 =
      feedbackGammaNWith M lam mu q alpha x s_m :=
    le_antisymm (feedbackGammaNWith_anti_of_rel_of_le hlam hmu hq0 hq1.le hα.le le_rfl hjoin hjoin
      ⟨le_rfl, by dsimp [s_m, s_m1]; omega⟩) (not_lt.mp hnot_lt)
  have hfs_m := feedbackGammaNWith_firstStep hlam hmu hq0 hq1.le hα.le hjoin s_m
  have hfs_m1 := feedbackGammaNWith_firstStep hlam hmu hq0 hq1.le hα.le hjoin s_m1
  rw [dite_eq_left_of_eq_true (eq_true (rfl : s_m.pos = 1)),
    dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_self m : s_m.total < M))] at hfs_m
  rw [dite_eq_left_of_eq_true (eq_true (rfl : s_m1.pos = 1))] at hfs_m1
  have hj_m1 : feedbackJoinProb x (s_m1.total + 1 : ℤ) = 0 := hjoin
  rw [hj_m1, zero_mul, zero_add, sub_zero, one_mul] at hfs_m1
  have hs_m1_eq : (⟨s_m.pos, s_m.total + 1, s_m.pos_ge, s_m.pos_le.trans (Nat.le_succ _),
      Nat.lt_succ_self m⟩ : FeedbackTransient M) = s_m1 := rfl
  rw [hs_m1_eq, heq_1] at hfs_m
  have harr_m : feedbackJoinProb x (s_m.total + 1 : ℤ) * feedbackGammaNWith M lam mu q alpha x s_m +
      (1 - feedbackJoinProb x (s_m.total + 1 : ℤ)) * feedbackGammaNWith M lam mu q alpha x s_m =
      feedbackGammaNWith M lam mu q alpha x s_m := by ring
  rw [harr_m] at hfs_m
  rw [heq_1] at hfs_m1
  have hdm_eq : (⟨s_m.total, s_m.total, s_m.pos_ge.trans s_m.pos_le, le_rfl, s_m.total_le⟩ :
      FeedbackTransient M) = d_m := rfl
  have hdm1_eq : (⟨s_m1.total, s_m1.total, s_m1.pos_ge.trans s_m1.pos_le, le_rfl, s_m1.total_le⟩ :
      FeedbackTransient M) = d_m1 := rfl
  rw [hdm_eq] at hfs_m; rw [hdm1_eq] at hfs_m1
  have heq_diag : feedbackGammaNWith M lam mu q alpha x d_m1 =
      feedbackGammaNWith M lam mu q alpha x d_m :=
    mul_left_cancel₀ (mul_ne_zero hmu.ne' (sub_pos.mpr hq1).ne') (by linarith)
  have hfs_d := feedbackGammaNWith_firstStep hlam hmu hq0 hq1.le hα.le hjoin d_m1
  have hd_ne1 : d_m1.pos ≠ 1 := by dsimp [d_m1]; omega
  rw [dite_eq_right_of_eq_false (eq_false hd_ne1)] at hfs_d
  have hd_join : feedbackJoinProb x (d_m1.total + 1 : ℤ) = 0 := hjoin
  rw [hd_join, zero_mul, zero_add, sub_zero, one_mul] at hfs_d
  have hd_dn1 : (⟨d_m1.pos - 1, d_m1.total - 1, by have := d_m1.pos_ge; omega,
      by have := d_m1.pos_le; omega, by have := d_m1.total_le; omega⟩ : FeedbackTransient M) =
      d_m := rfl
  let s_mm1 : FeedbackTransient M := ⟨m, m + 1, hm, Nat.le_succ m, le_rfl⟩
  have hd_dn2 : (⟨d_m1.pos - 1, d_m1.total, by have := d_m1.pos_ge; omega,
      by have := d_m1.pos_le; omega, d_m1.total_le⟩ : FeedbackTransient M) = s_mm1 := rfl
  rw [hd_dn1, hd_dn2, heq_diag] at hfs_d
  have h_mm1_le : feedbackGammaNWith M lam mu q alpha x s_mm1 ≤
      feedbackGammaNWith M lam mu q alpha x d_m :=
    feedbackGammaNWith_anti_of_rel_of_le hlam hmu hq0 hq1.le hα.le le_rfl hjoin hjoin
      ⟨le_rfl, by dsimp [d_m, s_mm1]; omega⟩
  have h_dm_pos := feedbackGammaNWith_diag_pos hlam hmu hq0 hq1.le hα.le hjoin hm (Nat.le_succ m)
  have h1 : (mu + alpha) * feedbackGammaNWith M lam mu q alpha x d_m ≤
      mu * feedbackGammaNWith M lam mu q alpha x d_m := by
    nlinarith [mul_nonneg hmu.le (sub_pos.mpr hq1).le, h_mm1_le, hfs_d]
  nlinarith [mul_pos hα h_dm_pos]

private lemma feedbackGammaRWith_one_succ_lt_one {m : ℕ} (hm : 1 ≤ m)
    {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha)
    (hjoin : feedbackJoinProb x (((m + 1 : ℕ) : ℤ) + 1) = 0) :
    feedbackGammaRWith (m + 1) lam mu q alpha x ⟨1, m + 1, le_rfl, by omega, le_rfl⟩ <
      feedbackGammaRWith (m + 1) lam mu q alpha x ⟨1, m, le_rfl, hm, Nat.le_succ m⟩ := by
  let M := m + 1
  let s_m : FeedbackTransient M := ⟨1, m, le_rfl, hm, Nat.le_succ m⟩
  let s_m1 : FeedbackTransient M := ⟨1, m + 1, le_rfl, by omega, le_rfl⟩
  let d_m : FeedbackTransient M := ⟨m, m, hm, le_rfl, Nat.le_succ m⟩
  let d_m1 : FeedbackTransient M := ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩
  by_contra hnot_lt
  have heq_1 : feedbackGammaRWith M lam mu q alpha x s_m1 =
      feedbackGammaRWith M lam mu q alpha x s_m :=
    le_antisymm (feedbackGammaRWith_anti_of_rel_of_le hlam hmu hq0 hq1.le hα.le le_rfl hjoin hjoin
      ⟨le_rfl, by dsimp [s_m, s_m1]; omega⟩) (not_lt.mp hnot_lt)
  have hfs_m := feedbackGammaRWith_firstStep hlam hmu hq0 hq1.le hα.le hjoin s_m
  have hfs_m1 := feedbackGammaRWith_firstStep hlam hmu hq0 hq1.le hα.le hjoin s_m1
  rw [dite_eq_left_of_eq_true (eq_true (rfl : s_m.pos = 1)),
    dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_self m : s_m.total < M))] at hfs_m
  rw [dite_eq_left_of_eq_true (eq_true (rfl : s_m1.pos = 1))] at hfs_m1
  have hj_m1 : feedbackJoinProb x (s_m1.total + 1 : ℤ) = 0 := hjoin
  rw [hj_m1, zero_mul, zero_add, sub_zero, one_mul] at hfs_m1
  have hs_m1_eq : (⟨s_m.pos, s_m.total + 1, s_m.pos_ge, s_m.pos_le.trans (Nat.le_succ _),
      Nat.lt_succ_self m⟩ : FeedbackTransient M) = s_m1 := rfl
  rw [hs_m1_eq, heq_1] at hfs_m
  have harr_m : feedbackJoinProb x (s_m.total + 1 : ℤ) * feedbackGammaRWith M lam mu q alpha x s_m +
      (1 - feedbackJoinProb x (s_m.total + 1 : ℤ)) * feedbackGammaRWith M lam mu q alpha x s_m =
      feedbackGammaRWith M lam mu q alpha x s_m := by ring
  rw [harr_m] at hfs_m
  rw [heq_1] at hfs_m1
  have hdm_eq : (⟨s_m.total, s_m.total, s_m.pos_ge.trans s_m.pos_le, le_rfl, s_m.total_le⟩ :
      FeedbackTransient M) = d_m := rfl
  have hdm1_eq : (⟨s_m1.total, s_m1.total, s_m1.pos_ge.trans s_m1.pos_le, le_rfl, s_m1.total_le⟩ :
      FeedbackTransient M) = d_m1 := rfl
  rw [hdm_eq] at hfs_m; rw [hdm1_eq] at hfs_m1
  have heq_diag : feedbackGammaRWith M lam mu q alpha x d_m1 =
      feedbackGammaRWith M lam mu q alpha x d_m :=
    mul_left_cancel₀ (mul_ne_zero hmu.ne' (sub_pos.mpr hq1).ne') (by linarith)
  have hfs_d := feedbackGammaRWith_firstStep hlam hmu hq0 hq1.le hα.le hjoin d_m1
  have hd_ne1 : d_m1.pos ≠ 1 := by dsimp [d_m1]; omega
  rw [dite_eq_right_of_eq_false (eq_false hd_ne1)] at hfs_d
  have hd_join : feedbackJoinProb x (d_m1.total + 1 : ℤ) = 0 := hjoin
  rw [hd_join, zero_mul, zero_add, sub_zero, one_mul] at hfs_d
  have hd_dn1 : (⟨d_m1.pos - 1, d_m1.total - 1, by have := d_m1.pos_ge; omega,
      by have := d_m1.pos_le; omega, by have := d_m1.total_le; omega⟩ : FeedbackTransient M) =
      d_m := rfl
  let s_mm1 : FeedbackTransient M := ⟨m, m + 1, hm, Nat.le_succ m, le_rfl⟩
  have hd_dn2 : (⟨d_m1.pos - 1, d_m1.total, by have := d_m1.pos_ge; omega,
      by have := d_m1.pos_le; omega, d_m1.total_le⟩ : FeedbackTransient M) = s_mm1 := rfl
  rw [hd_dn1, hd_dn2, heq_diag] at hfs_d
  have h_mm1_le : feedbackGammaRWith M lam mu q alpha x s_mm1 ≤
      feedbackGammaRWith M lam mu q alpha x d_m :=
    feedbackGammaRWith_anti_of_rel_of_le hlam hmu hq0 hq1.le hα.le le_rfl hjoin hjoin
      ⟨le_rfl, by dsimp [d_m, s_mm1]; omega⟩
  have hr_0 : 0 ≤ feedbackJoinProb x (d_m1.total : ℤ) := feedbackJoinProb_nonneg x _
  have hc2 : 0 ≤ mu * (1 - q) * feedbackJoinProb x (d_m1.total : ℤ) :=
    mul_nonneg (mul_nonneg hmu.le (sub_pos.mpr hq1).le) hr_0
  have h_dm_pos := feedbackGammaRWith_diag_pos hlam hmu hq0 hq1.le hα.le hjoin hm (Nat.le_succ m)
  have h1 : (mu + alpha) * feedbackGammaRWith M lam mu q alpha x d_m ≤
      mu * feedbackGammaRWith M lam mu q alpha x d_m := by
    nlinarith [mul_le_mul_of_nonneg_left h_mm1_le hc2, hfs_d]
  nlinarith [mul_pos hα h_dm_pos]

/-- Strict decrease on $[m, m + 1]$ ($m \ge 1$) of
$x \mapsto \mathbb{E}[e^{-\alpha W_{m+1,m+1}^{(x)}}]$ when $\lambda > 0, \mu > 0, 0 < q < 1,
\alpha > 0$ (Section 3, line 351). -/
theorem strictAntiOn_feedbackGammaEntryN_Icc {m : ℕ} (hm : 1 ≤ m)
    {lam mu q alpha : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha) :
    StrictAntiOn (fun x : ℝ ↦ feedbackGammaEntryN lam mu q alpha x (m + 1) (m + 1))
      (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  dsimp only
  let M := m + 1
  have hj1 := feedbackJoinProb_add_two_zero_of_mem_Icc hx₁
  have hj2 := feedbackJoinProb_add_two_zero_of_mem_Icc hx₂
  have hx1_0 : 0 ≤ x₁ := (Nat.cast_nonneg m).trans hx₁.1
  have hx2_0 : 0 ≤ x₂ := (Nat.cast_nonneg m).trans hx₂.1
  rw [feedbackGammaEntryN_eq_feedbackGammaNWith hlam.le hmu hq0 hq1.le hα.le hx2_0 hj2
      (by omega) le_rfl le_rfl,
    feedbackGammaEntryN_eq_feedbackGammaNWith hlam.le hmu hq0 hq1.le hα.le hx1_0 hj1
      (by omega) le_rfl le_rfl]
  let P₁ := feedbackTransProbNWith M lam mu q alpha x₁
  let P₂ := feedbackTransProbNWith M lam mu q alpha x₂
  let g₁ := feedbackGammaNWith M lam mu q alpha x₁
  let g₂ := feedbackGammaNWith M lam mu q alpha x₂
  have hden_pos : 0 < lam + mu + alpha := by linarith
  have hdiff_poiss : ((1 : Matrix _ _ ℝ) - P₁) *ᵥ (g₁ - g₂) = (P₁ - P₂) *ᵥ g₂ := by
    have hp1 := feedbackGammaNWith_poisson hlam.le hmu hq0 hq1.le hα.le hj1
    have hp2 := feedbackGammaNWith_poisson hlam.le hmu hq0 hq1.le hα.le hj2
    calc ((1 : Matrix _ _ ℝ) - P₁) *ᵥ (g₁ - g₂)
        = ((1 : Matrix _ _ ℝ) - P₁) *ᵥ g₁ - ((1 : Matrix _ _ ℝ) - P₁) *ᵥ g₂ :=
          Matrix.mulVec_sub _ _ _
      _ = ((1 : Matrix _ _ ℝ) - P₂) *ᵥ g₂ - ((1 : Matrix _ _ ℝ) - P₁) *ᵥ g₂ := by rw [hp1, hp2]
      _ = (P₁ - P₂) *ᵥ g₂ := by
          rw [← Matrix.sub_mulVec]; congr 1; ext a b; simp [Matrix.sub_apply]
  have hrhs_eval : ∀ t : FeedbackTransient M,
      ((P₁ - P₂) *ᵥ g₂) t =
        if h : t.total = m then
          (lam * (x₂ - x₁) / (lam + mu + alpha)) *
            (g₂ t - g₂ ⟨t.pos, m + 1, t.pos_ge, t.pos_le.trans (by omega), le_rfl⟩)
        else 0 := by
    intro t
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      sum_feedbackTransProbNWith_mul lam mu q alpha x₁ hj1 g₂ t,
      sum_feedbackTransProbNWith_mul lam mu q alpha x₂ hj2 g₂ t]
    by_cases htm : t.total = m
    · rw [dite_eq_left_of_eq_true (eq_true htm)]
      have hlt_M : t.total < M := by omega
      rw [dite_eq_left_of_eq_true (eq_true hlt_M)]
      have hp1_val : feedbackJoinProb x₁ (t.total + 1 : ℤ) = x₁ - (m : ℝ) := by
        simpa [htm] using feedbackJoinProb_succ_eq_sub_on_Icc hx₁
      have hp2_val : feedbackJoinProb x₂ (t.total + 1 : ℤ) = x₂ - (m : ℝ) := by
        simpa [htm] using feedbackJoinProb_succ_eq_sub_on_Icc hx₂
      rw [hp1_val, hp2_val]
      have ht_cast : (⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), hlt_M⟩ :
          FeedbackTransient M) =
          ⟨t.pos, m + 1, t.pos_ge, t.pos_le.trans (by omega), le_rfl⟩ := by ext <;> simp [htm]
      rw [ht_cast]; ring
    · rw [dite_eq_right_of_eq_false (eq_false htm)]
      have hp_eq : feedbackJoinProb x₁ (t.total + 1 : ℤ) =
          feedbackJoinProb x₂ (t.total + 1 : ℤ) := by
        rcases lt_trichotomy t.total m with hlt_m | heq_m | hgt_m
        · rw [feedbackJoinProb_of_le x₁ (by have := Int.le_floor.mpr hx₁.1; omega),
            feedbackJoinProb_of_le x₂ (by have := Int.le_floor.mpr hx₂.1; omega)]
        · exact absurd heq_m htm
        · have htot_M : t.total = m + 1 := by have := t.total_le; omega
          have hj1' : feedbackJoinProb x₁ (t.total + 1 : ℤ) = 0 := by simpa [htot_M] using hj1
          have hj2' : feedbackJoinProb x₂ (t.total + 1 : ℤ) = 0 := by simpa [htot_M] using hj2
          rw [hj1', hj2']
      rw [hp_eq]; ring
  have hrhs_nn : ∀ t : FeedbackTransient M, 0 ≤ ((P₁ - P₂) *ᵥ g₂) t := fun t ↦ by
    rw [hrhs_eval t]
    split_ifs with htm
    · exact mul_nonneg (div_nonneg (mul_nonneg hlam.le (by linarith)) hden_pos.le)
        (sub_nonneg.mpr (feedbackGammaNWith_anti_of_rel_of_le hlam.le hmu hq0 hq1.le hα.le
          le_rfl hj2 hj2 ⟨le_rfl, by have := t.pos_le; dsimp; omega⟩))
    · exact le_rfl
  let s_top : FeedbackTransient M := ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩
  let s_1m : FeedbackTransient M := ⟨1, m, le_rfl, hm, Nat.le_succ m⟩
  have hrhs_pos : 0 < ((P₁ - P₂) *ᵥ g₂) s_1m := by
    rw [hrhs_eval s_1m, dite_eq_left_of_eq_true (eq_true rfl)]
    exact mul_pos (div_pos (mul_pos hlam (sub_pos.mpr hlt)) hden_pos)
      (sub_pos.mpr (feedbackGammaNWith_one_succ_lt_one hm hlam.le hmu hq0 hq1 hα hj2))
  have hwalk_pos : 0 < (P₁ ^ m) s_top s_1m := by
    have hstep_q : 0 < P₁ s_top ⟨m, m, hm, le_rfl, Nat.le_succ m⟩ := by
      dsimp only [P₁]; rw [feedbackTransProbNWith_def]
      have hne1 : s_top.pos ≠ 1 := by dsimp [s_top]; omega
      have hp1 : 0 ≤ feedbackJoinProb x₁ (s_top.total + 1 : ℤ) := feedbackJoinProb_nonneg x₁ _
      have hp2 : 0 ≤ 1 - feedbackJoinProb x₁ (s_top.total + 1 : ℤ) :=
        sub_nonneg.mpr (feedbackJoinProb_le_one x₁ _)
      have hq' : 0 ≤ 1 - q := (sub_pos.mpr hq1).le
      have harr_nn : 0 ≤ (if m = s_top.pos ∧ m = s_top.total + 1 then
          lam * feedbackJoinProb x₁ (s_top.total + 1 : ℤ) / (lam + mu + alpha) else 0) +
          (if m = s_top.pos ∧ m = s_top.total then
            lam * (1 - feedbackJoinProb x₁ (s_top.total + 1 : ℤ)) / (lam + mu + alpha) else 0) :=
        by split_ifs <;> positivity
      have hsvc_eq : (if s_top.pos = 1 then
          if m = s_top.total ∧ m = s_top.total then mu * (1 - q) / (lam + mu + alpha) else 0
        else
          (if m = s_top.pos - 1 ∧ m = s_top.total - 1 then mu * q / (lam + mu + alpha) else 0) +
          (if m = s_top.pos - 1 ∧ m = s_top.total then
            mu * (1 - q) / (lam + mu + alpha) else 0)) =
          mu * q / (lam + mu + alpha) := by
        have h1 : m = s_top.pos - 1 ∧ m = s_top.total - 1 := by simp [s_top]
        have h2 : ¬ (m = s_top.pos - 1 ∧ m = s_top.total) := by simp [s_top]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero]
      dsimp only; rw [hsvc_eq]; linarith [div_pos (mul_pos hmu hq0) hden_pos]
    have hstep_1q : ∀ k : ℕ, ∀ hk1 : 1 ≤ k, ∀ hkm : k + 1 ≤ m,
        0 < P₁ ⟨k + 1, m, by omega, hkm, Nat.le_succ m⟩ ⟨k, m, hk1, by omega, Nat.le_succ m⟩ := by
      intro k hk1 hkm
      dsimp only [P₁]; rw [feedbackTransProbNWith_def]
      have hne1 : k + 1 ≠ 1 := by omega
      have hp1 : 0 ≤ feedbackJoinProb x₁ ((m : ℤ) + 1) := feedbackJoinProb_nonneg x₁ _
      have hp2 : 0 ≤ 1 - feedbackJoinProb x₁ ((m : ℤ) + 1) :=
        sub_nonneg.mpr (feedbackJoinProb_le_one x₁ _)
      have hq' : 0 < 1 - q := sub_pos.mpr hq1
      have harr_nn : 0 ≤ (if k = k + 1 ∧ m = m + 1 then
          lam * feedbackJoinProb x₁ ((m : ℤ) + 1) / (lam + mu + alpha) else 0) +
          (if k = k + 1 ∧ m = m then
            lam * (1 - feedbackJoinProb x₁ ((m : ℤ) + 1)) / (lam + mu + alpha) else 0) := by
        split_ifs <;> positivity
      have hsvc_eq : (if k + 1 = 1 then
          if k = m ∧ m = m then mu * (1 - q) / (lam + mu + alpha) else 0
        else
          (if k = (k + 1) - 1 ∧ m = m - 1 then mu * q / (lam + mu + alpha) else 0) +
          (if k = (k + 1) - 1 ∧ m = m then mu * (1 - q) / (lam + mu + alpha) else 0)) =
          mu * (1 - q) / (lam + mu + alpha) := by
        have h1 : ¬ (k = (k + 1) - 1 ∧ m = m - 1) := by omega
        have h2 : k = (k + 1) - 1 ∧ m = m := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h, zero_add]
      dsimp only; rw [hsvc_eq]; linarith [div_pos (mul_pos hmu hq') hden_pos]
    have hchain : ∀ r : ℕ, ∀ hrm : r < m,
        0 < (P₁ ^ (r + 1)) s_top ⟨m - r, m, by omega, by omega, Nat.le_succ m⟩ := by
      intro r
      induction r with
      | zero => intro _; simpa [pow_one] using hstep_q
      | succ r ih =>
        intro hrm
        rw [pow_succ, Matrix.mul_apply]
        let mid : FeedbackTransient M := ⟨m - r, m, by omega, by omega, Nat.le_succ m⟩
        let dst : FeedbackTransient M := ⟨m - (r + 1), m, by omega, by omega, Nat.le_succ m⟩
        have hstep_mid : 0 < P₁ mid dst := by
          have heq_mid : mid = ⟨(m - (r + 1)) + 1, m, by omega, by omega, Nat.le_succ m⟩ :=
            FeedbackTransient.ext (by dsimp [mid]; omega) rfl
          rw [heq_mid]; exact hstep_1q (m - (r + 1)) (by omega) (by omega)
        have hP_nn := feedbackTransProbNWith_nonneg (M := M) (x := x₁)
          hlam.le hmu.le hq0.le hq1.le hα.le
        exact lt_of_lt_of_le (mul_pos (ih (by omega)) hstep_mid)
          (Finset.single_le_sum (fun u _ ↦ mul_nonneg
            (Matrix.pow_apply_nonneg hP_nn (r + 1) s_top u) (hP_nn u dst))
            (Finset.mem_univ mid))
    have hm_eq : m = (m - 1) + 1 := by omega
    have hdst_eq : (⟨m - (m - 1), m, by omega, by omega, Nat.le_succ m⟩ : FeedbackTransient M) =
        s_1m := FeedbackTransient.ext (by dsimp [s_1m]; omega) rfl
    have h := hchain (m - 1) (by omega)
    rwa [← hm_eq, hdst_eq] at h
  have hinv_pos : 0 < (((1 : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ) - P₁)⁻¹)
      s_top s_1m := by
    have hρ₁ := perronRoot_feedbackTransProbNWith_lt_one hlam.le hmu hq0 hq1.le hα.le hj1
    have hsum := Pi.hasSum.mp (Pi.hasSum.mp
      (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ₁) s_top) s_1m
    have hP_nn := feedbackTransProbNWith_nonneg (M := M) (x := x₁)
      hlam.le hmu.le hq0.le hq1.le hα.le
    exact lt_of_lt_of_le hwalk_pos
      (by
        rw [← hsum.tsum_eq]
        exact hsum.summable.le_tsum m fun k _ ↦ Matrix.pow_apply_nonneg hP_nn k s_top s_1m)
  have hu₁ := isUnit_one_sub_feedbackTransProbNWith hlam.le hmu hq0 hq1.le hα.le hj1
  have hg_diff_eq : (g₁ - g₂) s_top =
      ((((1 : Matrix _ _ ℝ) - P₁)⁻¹ *ᵥ ((P₁ - P₂) *ᵥ g₂)) s_top) := by
    rw [← hdiff_poiss, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu₁), Matrix.one_mulVec]
  have hsub_pos : 0 < g₁ s_top - g₂ s_top := by
    change 0 < (g₁ - g₂) s_top
    rw [hg_diff_eq, Matrix.mulVec, dotProduct]
    exact lt_of_lt_of_le (mul_pos hinv_pos hrhs_pos)
      (Finset.single_le_sum (fun u _ ↦ mul_nonneg
        (inv_one_sub_feedbackTransProbNWith_nonneg hlam.le hmu hq0 hq1.le hα.le hj1 s_top u)
        (hrhs_nn u)) (Finset.mem_univ s_1m))
  linarith

/-- Strict decrease on $[m, m + 1]$ ($m \ge 1$) of
$x \mapsto \mathbb{E}[e^{-\alpha \widehat{W}_{m+1,m+1}^{(m+1, x)}}]$ when $\lambda > 0, \mu > 0,
0 < q < 1, \alpha > 0$. -/
theorem strictAntiOn_feedbackGammaEntryR_Icc {m : ℕ} (hm : 1 ≤ m)
    {lam mu q alpha : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha) :
    StrictAntiOn (fun x : ℝ ↦ feedbackGammaEntryR lam mu q alpha x (m + 1) (m + 1) (m + 1))
      (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  dsimp only
  let M := m + 1
  have hj1 := feedbackJoinProb_add_two_zero_of_mem_Icc hx₁
  have hj2 := feedbackJoinProb_add_two_zero_of_mem_Icc hx₂
  have hvalid : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := ⟨by omega, le_rfl, le_rfl⟩
  rw [feedbackGammaEntryR_def, feedbackGammaEntryR_def,
    dite_eq_left_of_eq_true (eq_true hvalid), dite_eq_left_of_eq_true (eq_true hvalid)]
  let P₁ := feedbackTransProbRWith M lam mu q alpha x₁
  let P₂ := feedbackTransProbRWith M lam mu q alpha x₂
  let g₁ := feedbackGammaRWith M lam mu q alpha x₁
  let g₂ := feedbackGammaRWith M lam mu q alpha x₂
  have hden_pos : 0 < lam + mu + alpha := by linarith
  have hdiff_poiss : ((1 : Matrix _ _ ℝ) - P₁) *ᵥ (g₁ - g₂) = (P₁ - P₂) *ᵥ g₂ := by
    have hp1 := feedbackGammaRWith_poisson hlam.le hmu hq0 hq1.le hα.le hj1
    have hp2 := feedbackGammaRWith_poisson hlam.le hmu hq0 hq1.le hα.le hj2
    calc ((1 : Matrix _ _ ℝ) - P₁) *ᵥ (g₁ - g₂)
        = ((1 : Matrix _ _ ℝ) - P₁) *ᵥ g₁ - ((1 : Matrix _ _ ℝ) - P₁) *ᵥ g₂ :=
          Matrix.mulVec_sub _ _ _
      _ = ((1 : Matrix _ _ ℝ) - P₂) *ᵥ g₂ - ((1 : Matrix _ _ ℝ) - P₁) *ᵥ g₂ := by rw [hp1, hp2]
      _ = (P₁ - P₂) *ᵥ g₂ := by
          rw [← Matrix.sub_mulVec]; congr 1; ext a b; simp [Matrix.sub_apply]
  have hrhs_eval : ∀ t : FeedbackTransient M,
      ((P₁ - P₂) *ᵥ g₂) t =
        if h : t.total = m then
          (lam * (x₂ - x₁) / (lam + mu + alpha)) *
            (g₂ t - g₂ ⟨t.pos, m + 1, t.pos_ge, t.pos_le.trans (by omega), le_rfl⟩)
        else if h2 : t.total = m + 1 ∧ t.pos ≠ 1 then
          (mu * (1 - q) * (x₂ - x₁) / (lam + mu + alpha)) *
            (g₂ ⟨t.pos - 1, m, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, Nat.le_succ m⟩ -
            g₂ ⟨t.pos - 1, m + 1, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, le_rfl⟩)
        else 0 := by
    intro t
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      sum_feedbackTransProbRWith_mul lam mu q alpha x₁ hj1 g₂ t,
      sum_feedbackTransProbRWith_mul lam mu q alpha x₂ hj2 g₂ t]
    by_cases htm : t.total = m
    · rw [dite_eq_left_of_eq_true (eq_true htm)]
      have hlt_M : t.total < M := by omega
      rw [dite_eq_left_of_eq_true (eq_true hlt_M)]
      have hp1_val : feedbackJoinProb x₁ (t.total + 1 : ℤ) = x₁ - (m : ℝ) := by
        simpa [htm] using feedbackJoinProb_succ_eq_sub_on_Icc hx₁
      have hp2_val : feedbackJoinProb x₂ (t.total + 1 : ℤ) = x₂ - (m : ℝ) := by
        simpa [htm] using feedbackJoinProb_succ_eq_sub_on_Icc hx₂
      have hr1_val : feedbackJoinProb x₁ (t.total : ℤ) = 1 :=
        feedbackJoinProb_of_le x₁ (by have := Int.le_floor.mpr hx₁.1; omega)
      have hr2_val : feedbackJoinProb x₂ (t.total : ℤ) = 1 :=
        feedbackJoinProb_of_le x₂ (by have := Int.le_floor.mpr hx₂.1; omega)
      rw [hp1_val, hp2_val, hr1_val, hr2_val]
      have ht_cast : (⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), hlt_M⟩ :
          FeedbackTransient M) =
          ⟨t.pos, m + 1, t.pos_ge, t.pos_le.trans (by omega), le_rfl⟩ := by ext <;> simp [htm]
      rw [ht_cast]
      by_cases ht1 : t.pos = 1
      · simp only [eq_true ht1, ↓reduceDIte]; ring
      · simp only [eq_false ht1, ↓reduceDIte]; ring
    · rw [dite_eq_right_of_eq_false (eq_false htm)]
      by_cases htm1 : t.total = m + 1
      · have hj1' : feedbackJoinProb x₁ (t.total + 1 : ℤ) = 0 := by simpa [htm1] using hj1
        have hj2' : feedbackJoinProb x₂ (t.total + 1 : ℤ) = 0 := by simpa [htm1] using hj2
        have hr1_val : feedbackJoinProb x₁ (t.total : ℤ) = x₁ - (m : ℝ) := by
          simpa [htm1] using feedbackJoinProb_succ_eq_sub_on_Icc hx₁
        have hr2_val : feedbackJoinProb x₂ (t.total : ℤ) = x₂ - (m : ℝ) := by
          simpa [htm1] using feedbackJoinProb_succ_eq_sub_on_Icc hx₂
        by_cases ht1 : t.pos = 1
        · have hnot2 : ¬ (t.total = m + 1 ∧ t.pos ≠ 1) := fun h ↦ h.2 ht1
          rw [hj1', hj2', hr1_val, hr2_val]
          simp only [eq_true ht1, ↓reduceDIte]
          rw [dite_eq_right_of_eq_false (eq_false hnot2)]
          ring
        · have h2_true : t.total = m + 1 ∧ t.pos ≠ 1 := ⟨htm1, ht1⟩
          rw [hj1', hj2', hr1_val, hr2_val]
          simp only [eq_false ht1, ↓reduceDIte, zero_mul, zero_add, sub_zero, one_mul]
          rw [dite_eq_left_of_eq_true (eq_true h2_true)]
          have hc1 : (⟨t.pos - 1, t.total - 1, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, by have := t.total_le; omega⟩ : FeedbackTransient M) =
              ⟨t.pos - 1, m, by have := t.pos_ge; omega,
                by have := t.pos_le; omega, Nat.le_succ m⟩ := by ext <;> simp [htm1]
          have hc2 : (⟨t.pos - 1, t.total, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, t.total_le⟩ : FeedbackTransient M) =
              ⟨t.pos - 1, m + 1, by have := t.pos_ge; omega,
                by have := t.pos_le; omega, le_rfl⟩ :=
            FeedbackTransient.ext rfl htm1
          rw [hc1, hc2]; ring
      · have hnot2 : ¬ (t.total = m + 1 ∧ t.pos ≠ 1) := fun h ↦ htm1 h.1
        rw [dite_eq_right_of_eq_false (eq_false hnot2)]
        have hlt_m : t.total < m := by have := t.total_le; omega
        have hp1_val : feedbackJoinProb x₁ (t.total + 1 : ℤ) = 1 :=
          feedbackJoinProb_of_le x₁ (by have := Int.le_floor.mpr hx₁.1; omega)
        have hp2_val : feedbackJoinProb x₂ (t.total + 1 : ℤ) = 1 :=
          feedbackJoinProb_of_le x₂ (by have := Int.le_floor.mpr hx₂.1; omega)
        have hr1_val : feedbackJoinProb x₁ (t.total : ℤ) = 1 :=
          feedbackJoinProb_of_le x₁ (by have := Int.le_floor.mpr hx₁.1; omega)
        have hr2_val : feedbackJoinProb x₂ (t.total : ℤ) = 1 :=
          feedbackJoinProb_of_le x₂ (by have := Int.le_floor.mpr hx₂.1; omega)
        rw [hp1_val, hp2_val, hr1_val, hr2_val]; ring
  have hrhs_nn : ∀ t : FeedbackTransient M, 0 ≤ ((P₁ - P₂) *ᵥ g₂) t := fun t ↦ by
    rw [hrhs_eval t]
    split_ifs with htm htm2
    · exact mul_nonneg (div_nonneg (mul_nonneg hlam.le (by linarith)) hden_pos.le)
        (sub_nonneg.mpr (feedbackGammaRWith_anti_of_rel_of_le hlam.le hmu hq0 hq1.le hα.le
          le_rfl hj2 hj2 ⟨le_rfl, by have := t.pos_le; dsimp; omega⟩))
    · exact mul_nonneg
        (div_nonneg (mul_nonneg (mul_nonneg hmu.le (sub_pos.mpr hq1).le) (by linarith))
          hden_pos.le)
        (sub_nonneg.mpr (feedbackGammaRWith_anti_of_rel_of_le hlam.le hmu hq0 hq1.le hα.le
          le_rfl hj2 hj2 ⟨le_rfl, by have := t.pos_le; dsimp; omega⟩))
    · exact le_rfl
  let s_top : FeedbackTransient M := ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩
  let s_1m : FeedbackTransient M := ⟨1, m, le_rfl, hm, Nat.le_succ m⟩
  have hrhs_pos : 0 < ((P₁ - P₂) *ᵥ g₂) s_1m := by
    rw [hrhs_eval s_1m, dite_eq_left_of_eq_true (eq_true rfl)]
    exact mul_pos (div_pos (mul_pos hlam (sub_pos.mpr hlt)) hden_pos)
      (sub_pos.mpr (feedbackGammaRWith_one_succ_lt_one hm hlam.le hmu hq0 hq1 hα hj2))
  have hwalk_pos : 0 < (P₁ ^ m) s_top s_1m := by
    have hstep_q : 0 < P₁ s_top ⟨m, m, hm, le_rfl, Nat.le_succ m⟩ := by
      dsimp only [P₁]; rw [feedbackTransProbRWith_def]
      have hne1 : s_top.pos ≠ 1 := by dsimp [s_top]; omega
      have hp1 : 0 ≤ feedbackJoinProb x₁ (s_top.total + 1 : ℤ) := feedbackJoinProb_nonneg x₁ _
      have hp2 : 0 ≤ 1 - feedbackJoinProb x₁ (s_top.total + 1 : ℤ) :=
        sub_nonneg.mpr (feedbackJoinProb_le_one x₁ _)
      have hr2 : 0 ≤ 1 - feedbackJoinProb x₁ (s_top.total : ℤ) :=
        sub_nonneg.mpr (feedbackJoinProb_le_one x₁ _)
      have hq' : 0 ≤ 1 - q := (sub_pos.mpr hq1).le
      have harr_nn : 0 ≤ (if m = s_top.pos ∧ m = s_top.total + 1 then
          lam * feedbackJoinProb x₁ (s_top.total + 1 : ℤ) / (lam + mu + alpha) else 0) +
          (if m = s_top.pos ∧ m = s_top.total then
            lam * (1 - feedbackJoinProb x₁ (s_top.total + 1 : ℤ)) / (lam + mu + alpha) else 0) :=
        by split_ifs <;> positivity
      have hsvc_eq : (if s_top.pos = 1 then
          if m = s_top.total ∧ m = s_top.total then mu * (1 - q) / (lam + mu + alpha) else 0
        else
          (if m = s_top.pos - 1 ∧ m = s_top.total - 1 then
            mu * (q + (1 - q) * (1 - feedbackJoinProb x₁ (s_top.total : ℤ))) / (lam + mu + alpha)
          else 0) +
          (if m = s_top.pos - 1 ∧ m = s_top.total then
            mu * (1 - q) * feedbackJoinProb x₁ (s_top.total : ℤ) / (lam + mu + alpha) else 0)) =
          mu * (q + (1 - q) * (1 - feedbackJoinProb x₁ (s_top.total : ℤ))) /
            (lam + mu + alpha) := by
        have h1 : m = s_top.pos - 1 ∧ m = s_top.total - 1 := by simp [s_top]
        have h2 : ¬ (m = s_top.pos - 1 ∧ m = s_top.total) := by simp [s_top]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero]
      have hnum_pos : 0 < mu * (q + (1 - q) * (1 - feedbackJoinProb x₁ (s_top.total : ℤ))) :=
        mul_pos hmu (add_pos_of_pos_of_nonneg hq0 (mul_nonneg hq' hr2))
      dsimp only; rw [hsvc_eq]; linarith [div_pos hnum_pos hden_pos]
    have hstep_1q : ∀ k : ℕ, ∀ hk1 : 1 ≤ k, ∀ hkm : k + 1 ≤ m,
        0 < P₁ ⟨k + 1, m, by omega, hkm, Nat.le_succ m⟩ ⟨k, m, hk1, by omega, Nat.le_succ m⟩ := by
      intro k hk1 hkm
      dsimp only [P₁]; rw [feedbackTransProbRWith_def]
      have hne1 : k + 1 ≠ 1 := by omega
      have hp1 : 0 ≤ feedbackJoinProb x₁ ((m : ℤ) + 1) := feedbackJoinProb_nonneg x₁ _
      have hp2 : 0 ≤ 1 - feedbackJoinProb x₁ ((m : ℤ) + 1) :=
        sub_nonneg.mpr (feedbackJoinProb_le_one x₁ _)
      have hr_m : feedbackJoinProb x₁ (m : ℤ) = 1 :=
        feedbackJoinProb_of_le x₁ (Int.le_floor.mpr hx₁.1)
      have hq' : 0 < 1 - q := sub_pos.mpr hq1
      have harr_nn : 0 ≤ (if k = k + 1 ∧ m = m + 1 then
          lam * feedbackJoinProb x₁ ((m : ℤ) + 1) / (lam + mu + alpha) else 0) +
          (if k = k + 1 ∧ m = m then
            lam * (1 - feedbackJoinProb x₁ ((m : ℤ) + 1)) / (lam + mu + alpha) else 0) := by
        split_ifs <;> positivity
      have hsvc_eq : (if k + 1 = 1 then
          if k = m ∧ m = m then mu * (1 - q) / (lam + mu + alpha) else 0
        else
          (if k = (k + 1) - 1 ∧ m = m - 1 then
            mu * (q + (1 - q) * (1 - feedbackJoinProb x₁ (m : ℤ))) / (lam + mu + alpha) else 0) +
          (if k = (k + 1) - 1 ∧ m = m then
            mu * (1 - q) * feedbackJoinProb x₁ (m : ℤ) / (lam + mu + alpha) else 0)) =
          mu * (1 - q) / (lam + mu + alpha) := by
        have h1 : ¬ (k = (k + 1) - 1 ∧ m = m - 1) := by omega
        have h2 : k = (k + 1) - 1 ∧ m = m := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h, zero_add, hr_m, mul_one]
      dsimp only; rw [hsvc_eq]; linarith [div_pos (mul_pos hmu hq') hden_pos]
    have hchain : ∀ r : ℕ, ∀ hrm : r < m,
        0 < (P₁ ^ (r + 1)) s_top ⟨m - r, m, by omega, by omega, Nat.le_succ m⟩ := by
      intro r
      induction r with
      | zero => intro _; simpa [pow_one] using hstep_q
      | succ r ih =>
        intro hrm
        rw [pow_succ, Matrix.mul_apply]
        let mid : FeedbackTransient M := ⟨m - r, m, by omega, by omega, Nat.le_succ m⟩
        let dst : FeedbackTransient M := ⟨m - (r + 1), m, by omega, by omega, Nat.le_succ m⟩
        have hstep_mid : 0 < P₁ mid dst := by
          have heq_mid : mid = ⟨(m - (r + 1)) + 1, m, by omega, by omega, Nat.le_succ m⟩ :=
            FeedbackTransient.ext (by dsimp [mid]; omega) rfl
          rw [heq_mid]; exact hstep_1q (m - (r + 1)) (by omega) (by omega)
        have hP_nn := feedbackTransProbRWith_nonneg (M := M) (x := x₁)
          hlam.le hmu.le hq0.le hq1.le hα.le
        exact lt_of_lt_of_le (mul_pos (ih (by omega)) hstep_mid)
          (Finset.single_le_sum (fun u _ ↦ mul_nonneg
            (Matrix.pow_apply_nonneg hP_nn (r + 1) s_top u) (hP_nn u dst))
            (Finset.mem_univ mid))
    have hm_eq : m = (m - 1) + 1 := by omega
    have hdst_eq : (⟨m - (m - 1), m, by omega, by omega, Nat.le_succ m⟩ : FeedbackTransient M) =
        s_1m := FeedbackTransient.ext (by dsimp [s_1m]; omega) rfl
    have h := hchain (m - 1) (by omega)
    rwa [← hm_eq, hdst_eq] at h
  have hinv_pos : 0 < (((1 : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ) - P₁)⁻¹)
      s_top s_1m := by
    have hρ₁ := perronRoot_feedbackTransProbRWith_lt_one hlam.le hmu hq0 hq1.le hα.le hj1
    have hsum := Pi.hasSum.mp (Pi.hasSum.mp
      (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ₁) s_top) s_1m
    have hP_nn := feedbackTransProbRWith_nonneg (M := M) (x := x₁)
      hlam.le hmu.le hq0.le hq1.le hα.le
    exact lt_of_lt_of_le hwalk_pos
      (by
        rw [← hsum.tsum_eq]
        exact hsum.summable.le_tsum m fun k _ ↦ Matrix.pow_apply_nonneg hP_nn k s_top s_1m)
  have hu₁ := isUnit_one_sub_feedbackTransProbRWith hlam.le hmu hq0 hq1.le hα.le hj1
  have hg_diff_eq : (g₁ - g₂) s_top =
      ((((1 : Matrix _ _ ℝ) - P₁)⁻¹ *ᵥ ((P₁ - P₂) *ᵥ g₂)) s_top) := by
    rw [← hdiff_poiss, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu₁), Matrix.one_mulVec]
  have hsub_pos : 0 < g₁ s_top - g₂ s_top := by
    change 0 < (g₁ - g₂) s_top
    rw [hg_diff_eq, Matrix.mulVec, dotProduct]
    exact lt_of_lt_of_le (mul_pos hinv_pos hrhs_pos)
      (Finset.single_le_sum (fun u _ ↦ mul_nonneg
        (inv_one_sub_feedbackTransProbRWith_nonneg hlam.le hmu hq0 hq1.le hα.le hj1 s_top u)
        (hrhs_nn u)) (Finset.mem_univ s_1m))
  linarith

private lemma continuous_apply_feedbackTransient {M : ℕ} (s : FeedbackTransient M) :
    Continuous (fun f : FeedbackTransient M → ℝ ↦ f s) :=
  continuous_apply s

/-- **Uniqueness Lemma** (Section 3, lines 340–352): if $m \ge 1$, $\lambda > 0$, $\mu > 0$,
$0 < q < 1$, $\alpha > 0$, and $z_{m+1,m+1}^{(m+1)}(\alpha) < 0 < z_{m+1,m+1}^{(m)}(\alpha)$,
then there exists a unique $x \in (m, m + 1)$ such that $z_{m+1,m+1}^{(x)}(\alpha) = 0$. -/
theorem existsUnique_feedbackPayoffN_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {lam mu q alpha v : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha)
    (hhi : feedbackPayoffN lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 1) (m + 1) < 0)
    (hlo : 0 < feedbackPayoffN lam mu q alpha v (m : ℝ) (m + 1) (m + 1)) :
    ∃! x : ℝ, x ∈ Set.Ioo (m : ℝ) (m + 1 : ℝ) ∧
      feedbackPayoffN lam mu q alpha v x (m + 1) (m + 1) = 0 := by
  let f : ℝ → ℝ := fun x ↦ feedbackPayoffN lam mu q alpha v x (m + 1) (m + 1)
  have hstrict : StrictAntiOn f (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    dsimp only [f]
    rw [feedbackPayoffN_def, feedbackPayoffN_def]
    exact sub_lt_sub_right
      (strictAntiOn_feedbackGammaEntryN_Icc hm hlam hmu hq0 hq1 hα hx₁ hx₂ hlt) v
  let s_top : FeedbackTransient (m + 1) := ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩
  have hcont : ContinuousOn f (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
    have hs : Set.EqOn (fun x ↦ feedbackGammaNWith (m + 1) lam mu q alpha x s_top - v) f
        (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun x hx ↦ by
      dsimp only [f, s_top]
      rw [feedbackPayoffN_def,
        feedbackGammaEntryN_eq_feedbackGammaNWith hlam.le hmu hq0 hq1.le hα.le
          ((Nat.cast_nonneg m).trans hx.1) (feedbackJoinProb_add_two_zero_of_mem_Icc hx)
          (by omega) le_rfl le_rfl]
    exact (((continuous_apply_feedbackTransient s_top).comp_continuousOn
      (continuousOn_feedbackGammaNWith_Icc hlam.le hmu hq0 hq1.le hα.le)).sub
      continuousOn_const).congr hs.symm
  have hcast : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hf_m1 : f ((m : ℝ) + 1) < 0 := by dsimp only [f]; rwa [hcast]
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ :=
    intermediate_value_Icc' (by linarith : (m : ℝ) ≤ m + 1) hcont ⟨hf_m1.le, hlo.le⟩
  have hx₀_Ioo : x₀ ∈ Set.Ioo (m : ℝ) (m + 1 : ℝ) :=
    ⟨lt_of_le_of_ne hx₀_mem.1 (fun h ↦ by subst h; exact hlo.ne' hx₀_zero),
      lt_of_le_of_ne hx₀_mem.2 (fun h ↦ by subst h; exact hf_m1.ne hx₀_zero)⟩
  refine ⟨x₀, ⟨hx₀_Ioo, hx₀_zero⟩, fun y ⟨hy_Ioo, hy_zero⟩ ↦ ?_⟩
  have hy_Icc : y ∈ Set.Icc (m : ℝ) (m + 1 : ℝ) := Set.Ioo_subset_Icc_self hy_Ioo
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · linarith [hstrict hy_Icc hx₀_mem hlt]
  · rfl
  · linarith [hstrict hx₀_mem hy_Icc hgt]

/-- $R$-case uniqueness on $(m, m + 1)$ ($m \ge 1$) for
$\widehat{z}_{m+1,m+1}^{(m+1, x)}(\alpha) = 0$ (used in `\label{theorem: ExNaCom}`). -/
theorem existsUnique_feedbackPayoffR_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {lam mu q alpha v : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < alpha)
    (hhi : feedbackPayoffR lam mu q alpha v ((m + 1 : ℕ) : ℝ) (m + 1) (m + 1) (m + 1) < 0)
    (hlo : 0 < feedbackPayoffR lam mu q alpha v (m : ℝ) (m + 1) (m + 1) (m + 1)) :
    ∃! x : ℝ, x ∈ Set.Ioo (m : ℝ) (m + 1 : ℝ) ∧
      feedbackPayoffR lam mu q alpha v x (m + 1) (m + 1) (m + 1) = 0 := by
  let f : ℝ → ℝ := fun x ↦ feedbackPayoffR lam mu q alpha v x (m + 1) (m + 1) (m + 1)
  have hstrict : StrictAntiOn f (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    dsimp only [f]
    rw [feedbackPayoffR_def, feedbackPayoffR_def]
    exact sub_lt_sub_right
      (strictAntiOn_feedbackGammaEntryR_Icc hm hlam hmu hq0 hq1 hα hx₁ hx₂ hlt) v
  let s_top : FeedbackTransient (m + 1) := ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩
  have hvalid : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := ⟨by omega, le_rfl, le_rfl⟩
  have hcont : ContinuousOn f (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
    have hs : Set.EqOn (fun x ↦ feedbackGammaRWith (m + 1) lam mu q alpha x s_top - v) f
        (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun x _ ↦ by
      dsimp only [f, s_top]
      rw [feedbackPayoffR_def, feedbackGammaEntryR_def, dite_eq_left_of_eq_true (eq_true hvalid)]
    exact (((continuous_apply_feedbackTransient s_top).comp_continuousOn
      (continuousOn_feedbackGammaRWith_Icc hlam.le hmu hq0 hq1.le hα.le)).sub
      continuousOn_const).congr hs.symm
  have hcast : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hf_m1 : f ((m : ℝ) + 1) < 0 := by dsimp only [f]; rwa [hcast]
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ :=
    intermediate_value_Icc' (by linarith : (m : ℝ) ≤ m + 1) hcont ⟨hf_m1.le, hlo.le⟩
  have hx₀_Ioo : x₀ ∈ Set.Ioo (m : ℝ) (m + 1 : ℝ) :=
    ⟨lt_of_le_of_ne hx₀_mem.1 (fun h ↦ by subst h; exact hlo.ne' hx₀_zero),
      lt_of_le_of_ne hx₀_mem.2 (fun h ↦ by subst h; exact hf_m1.ne hx₀_zero)⟩
  refine ⟨x₀, ⟨hx₀_Ioo, hx₀_zero⟩, fun y ⟨hy_Ioo, hy_zero⟩ ↦ ?_⟩
  have hy_Icc : y ∈ Set.Icc (m : ℝ) (m + 1 : ℝ) := Set.Ioo_subset_Icc_self hy_Ioo
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · linarith [hstrict hy_Icc hx₀_mem hlt]
  · rfl
  · linarith [hstrict hx₀_mem hy_Icc hgt]

end GeometricDecayAndUniqueness

/-! ### 2. Reneging vs Non-Reneging Payoff Comparison (Lemma 3) -/

section PayoffComparison

/-- Entrywise dominance $\bm{\gamma}_\alpha^{(x)} \le \widehat{\bm{\gamma}}_\alpha^{(M, x)}$ for any
cutoff $M$ with `feedbackJoinProb x (M + 1) = 0`: permitting reneging weakly increases the
expected discounted reward at every transient state. -/
theorem feedbackGammaNWith_le_feedbackGammaRWith {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    feedbackGammaNWith M lam mu q alpha x s ≤ feedbackGammaRWith M lam mu q alpha x s := by
  let PR := feedbackTransProbRWith M lam mu q alpha x
  let PN := feedbackTransProbNWith M lam mu q alpha x
  let gR := feedbackGammaRWith M lam mu q alpha x
  let gN := feedbackGammaNWith M lam mu q alpha x
  have hden_pos : 0 < lam + mu + alpha := by linarith
  have hdiff_poiss : ((1 : Matrix _ _ ℝ) - PR) *ᵥ (gR - gN) = (PR - PN) *ᵥ gN := by
    have hpR := feedbackGammaRWith_poisson hlam hmu hq0 hq1 hα hjoin
    have hpN := feedbackGammaNWith_poisson hlam hmu hq0 hq1 hα hjoin
    calc ((1 : Matrix _ _ ℝ) - PR) *ᵥ (gR - gN)
        = ((1 : Matrix _ _ ℝ) - PR) *ᵥ gR - ((1 : Matrix _ _ ℝ) - PR) *ᵥ gN :=
          Matrix.mulVec_sub _ _ _
      _ = ((1 : Matrix _ _ ℝ) - PN) *ᵥ gN - ((1 : Matrix _ _ ℝ) - PR) *ᵥ gN := by rw [hpR, hpN]
      _ = (PR - PN) *ᵥ gN := by
          rw [← Matrix.sub_mulVec]; congr 1; ext a b; simp [Matrix.sub_apply]
  have hrhs_nn : ∀ t : FeedbackTransient M, 0 ≤ ((PR - PN) *ᵥ gN) t := fun t ↦ by
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      sum_feedbackTransProbRWith_mul lam mu q alpha x hjoin gN t,
      sum_feedbackTransProbNWith_mul lam mu q alpha x hjoin gN t]
    by_cases ht1 : t.pos = 1
    · simp only [eq_true ht1, ↓reduceDIte]; linarith
    · simp only [eq_false ht1, ↓reduceDIte]
      have hsub :
          (lam * (feedbackJoinProb x (t.total + 1 : ℤ) *
              (if h : t.total < M then
                gN ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
            (1 - feedbackJoinProb x (t.total + 1 : ℤ)) * gN t) +
          (mu * (q + (1 - q) * (1 - feedbackJoinProb x (t.total : ℤ))) *
            gN ⟨t.pos - 1, t.total - 1, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, by have := t.total_le; omega⟩ +
          mu * (1 - q) * feedbackJoinProb x (t.total : ℤ) *
            gN ⟨t.pos - 1, t.total, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, t.total_le⟩)) / (lam + mu + alpha) -
          (lam * (feedbackJoinProb x (t.total + 1 : ℤ) *
              (if h : t.total < M then
                gN ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
            (1 - feedbackJoinProb x (t.total + 1 : ℤ)) * gN t) +
          (mu * q * gN ⟨t.pos - 1, t.total - 1, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, by have := t.total_le; omega⟩ +
          mu * (1 - q) * gN ⟨t.pos - 1, t.total, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, t.total_le⟩)) / (lam + mu + alpha) =
          (mu * (1 - q) * (1 - feedbackJoinProb x (t.total : ℤ)) / (lam + mu + alpha)) *
            (gN ⟨t.pos - 1, t.total - 1, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, by have := t.total_le; omega⟩ -
            gN ⟨t.pos - 1, t.total, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, t.total_le⟩) := by ring
      rw [hsub]
      refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hmu.le (sub_nonneg.mpr hq1))
        (sub_nonneg.mpr (feedbackJoinProb_le_one x _))) hden_pos.le) ?_
      exact sub_nonneg.mpr (feedbackGammaNWith_anti_of_rel_of_le hlam hmu hq0 hq1 hα le_rfl
        hjoin hjoin ⟨le_rfl, by have := t.pos_ge; have := t.pos_le; dsimp; omega⟩)
  have huR := isUnit_one_sub_feedbackTransProbRWith hlam hmu hq0 hq1 hα hjoin
  have hinv_eq : (gR - gN) s =
      ((((1 : Matrix _ _ ℝ) - PR)⁻¹ *ᵥ ((PR - PN) *ᵥ gN)) s) := by
    rw [← hdiff_poiss, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huR), Matrix.one_mulVec]
  have hnn : 0 ≤ (gR - gN) s := by
    rw [hinv_eq, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg
      (inv_one_sub_feedbackTransProbRWith_nonneg hlam hmu hq0 hq1 hα hjoin s t) (hrhs_nn t)
  dsimp [gR, gN] at hnn; linarith

/-- **Lemma 3** (`\label{lemma:ECompareZ}`, part 1): For all thresholds $x \ge 0$ and joining
positions $1 \le j \le \lfloor x \rfloor + 1$,
$z_{j,j}^{(x)}(\alpha) \le \widehat{z}_{j,j}^{(\lfloor x \rfloor + 1, x)}(\alpha)$. -/
theorem feedbackPayoffN_le_feedbackPayoffR {lam mu q alpha v x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ feedbackCutoff x) :
    feedbackPayoffN lam mu q alpha v x j j ≤
      feedbackPayoffR lam mu q alpha v x (feedbackCutoff x) j j := by
  have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl
  rw [feedbackPayoffN_def, feedbackPayoffR_def,
    feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα hx hjoin hj1 le_rfl hjN,
    feedbackGammaEntryR_def, dite_eq_left_of_eq_true (eq_true ⟨hj1, le_rfl, hjN⟩)]
  exact sub_le_sub_right (feedbackGammaNWith_le_feedbackGammaRWith hlam hmu hq0 hq1 hα hjoin _) v

/-- When $x = m$ is an integer, $\widehat{P}_\alpha^{(m, m)} = P_\alpha^{(m)}$ on
`FeedbackTransient m` because $u^{(m)}(j) = 1$ for all $1 \le j \le m$ and $u^{(m)}(m + 1) = 0$. -/
lemma feedbackGammaRWith_natCast_eq_feedbackGammaNWith {m : ℕ} {lam mu q alpha : ℝ}
    (s : FeedbackTransient m) :
    feedbackGammaRWith m lam mu q alpha (m : ℝ) s =
      feedbackGammaNWith m lam mu q alpha (m : ℝ) s := by
  have hP_eq : feedbackTransProbRWith m lam mu q alpha (m : ℝ) =
      feedbackTransProbNWith m lam mu q alpha (m : ℝ) := by
    ext u w
    rw [feedbackTransProbRWith_def, feedbackTransProbNWith_def]
    have hr : feedbackJoinProb (m : ℝ) (u.total : ℤ) = 1 :=
      feedbackJoinProb_of_le (m : ℝ) (by rw [Int.floor_natCast]; exact_mod_cast u.total_le)
    simp only [hr, sub_self, mul_zero, add_zero, mul_one]
  rw [feedbackGammaRWith_def, feedbackGammaNWith_def, hP_eq]

/-- **Lemma 3** (`\label{lemma:ECompareZ}`, part 2): When $x = m$ is an integer, for every
$1 \le j \le m$,
$\widehat{z}_{j,j}^{(m, m)}(\alpha) = z_{j,j}^{(m)}(\alpha)$ and
$\widehat{z}_{j,j}^{(m + 1, m)}(\alpha) = z_{j,j}^{(m)}(\alpha)$. -/
theorem feedbackPayoffR_eq_feedbackPayoffN_of_natCast {m : ℕ} {lam mu q alpha v : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    feedbackPayoffR lam mu q alpha v (m : ℝ) m j j =
        feedbackPayoffN lam mu q alpha v (m : ℝ) j j ∧
      feedbackPayoffR lam mu q alpha v (m : ℝ) (m + 1) j j =
        feedbackPayoffN lam mu q alpha v (m : ℝ) j j := by
  have hjoin_m : feedbackJoinProb (m : ℝ) ((m : ℤ) + 1) = 0 := by
    rw [feedbackJoinProb_natCast_eq]; simp
  have hjoin_m1 : feedbackJoinProb (m : ℝ) (((m + 1 : ℕ) : ℤ) + 1) = 0 := by
    rw [feedbackJoinProb_natCast_eq]; simp
  have heN : feedbackGammaEntryN lam mu q alpha (m : ℝ) j j =
      feedbackGammaNWith m lam mu q alpha (m : ℝ) ⟨j, j, hj1, le_rfl, hjm⟩ :=
    feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα (Nat.cast_nonneg m) hjoin_m
      hj1 le_rfl hjm
  have heRm : feedbackGammaEntryR lam mu q alpha (m : ℝ) m j j =
      feedbackGammaNWith m lam mu q alpha (m : ℝ) ⟨j, j, hj1, le_rfl, hjm⟩ := by
    rw [feedbackGammaEntryR_def, dite_eq_left_of_eq_true (eq_true ⟨hj1, le_rfl, hjm⟩)]
    exact feedbackGammaRWith_natCast_eq_feedbackGammaNWith _
  have heRm1 : feedbackGammaEntryR lam mu q alpha (m : ℝ) (m + 1) j j =
      feedbackGammaNWith m lam mu q alpha (m : ℝ) ⟨j, j, hj1, le_rfl, hjm⟩ := by
    rw [feedbackGammaEntryR_def,
      dite_eq_left_of_eq_true (eq_true ⟨hj1, le_rfl, hjm.trans (Nat.le_succ m)⟩),
      feedbackGammaRWith_restrict_eq hlam hmu hq0 hq1 hα hjoin_m hjoin_m1 (Nat.le_succ m)
        ⟨j, j, hj1, le_rfl, hjm⟩]
    exact feedbackGammaRWith_natCast_eq_feedbackGammaNWith _
  rw [feedbackPayoffR_def, feedbackPayoffR_def, feedbackPayoffN_def, heRm, heRm1, heN]
  exact ⟨rfl, rfl⟩

end PayoffComparison

end Papers.arxiv_2507_11263
