module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales Ponce, "Multimodal Search on a Line",
   arXiv:2502.07000, https://arxiv.org/abs/2502.07000. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07000.Discriminant
public import Papers.arxiv_2502_07000.PeriodExtraction
import Papers.arxiv_2502_07000.Crossing
import Papers.arxiv_2502_07000.OddLowerBound
import Papers.arxiv_2502_07000.RoundGeometry
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching Even-Mode Lower Bound

Proof of Theorem 4 (`thm:even_lowbound`, `even_lowbound`) from Section 3 of
Coleman–Ivanov–Kranakis–Krizanc–Morales Ponce (`arXiv:2502.07000`).

## Main definitions

- `periodFinishTime`, `periodFinishRadius`: the completion time `T_i` of period `i` and its
  associated radius `|y_i|` (`main.tex:692-693`).

## Main results

- `even_lowbound` (Theorem 4, `thm:even_lowbound`): for even `p ≥ 2`, every `SearchAlgorithm p`
  has `ENNReal.ofReal (evenOptCR p) ≤ competitiveRatio A`.
-/

public section

namespace Papers.arxiv_2502_07000

open scoped ENNReal

/-- Completion time `T_i` of period `i`: the infimum time at which the central island in direction
`(-1)^i` reaches `r_{i+2} = |x_i|` (`main.tex:692`). -/
noncomputable def periodFinishTime {p : ℕ} (B : SearchAlgorithm p) (i : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ periodRadius B (i + 2) ≤ centralIslandRadius B i t}

/-- Signed-direction radius `b_i = (-1)^i * B.pos (T_i)` at completion time `T_i`
(`main.tex:693`). -/
noncomputable def periodFinishRadius {p : ℕ} (B : SearchAlgorithm p) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * B.pos (periodFinishTime B i)

/-- Key invariants of `T_i = periodFinishTime B i` and `b_i = periodFinishRadius B i`. -/
private lemma periodFinish_props {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) {c : ℝ}
    (hc : 0 ≤ c) (hcr : competitiveRatio A ≤ ENNReal.ofReal c) :
    let B := normalizeSide A
    ∀ i : ℕ,
      periodTime B i ≤ periodFinishTime B i ∧
      periodFinishTime B i ≤ periodTime B (i + 1) ∧
      (∀ ε : ℝ, 0 < ε →
        periodRadius B (i + 2) ≤ centralIslandRadius B i (periodFinishTime B i + ε)) ∧
      periodRadius B i ≤ periodFinishRadius B i ∧
      periodFinishRadius B i ≤ periodRadius B (i + 2) ∧
      B.pos (periodFinishTime B i) = (-1 : ℝ) ^ i * periodFinishRadius B i ∧
      periodFinishTime B i ≤ c * periodFinishRadius B i ∧
      periodFinishTime B i + periodFinishRadius B i + periodRadius B (i + 1) ≤
        periodTime B (i + 1) := by
  dsimp only
  set B := normalizeSide A
  obtain ⟨hcrB_eq, hinv⟩ := period_invariants hp A hc hcr
  have hcrB : competitiveRatio B ≤ ENNReal.ofReal c := hcrB_eq ▸ hcr
  intro i
  obtain ⟨hti, hri, hstrict, _, hposi, _, hbef, haft, hcr1_i⟩ := hinv i
  obtain ⟨hti1, hri1, _, _, hposi1, _, _, _, _⟩ := hinv (i + 1)
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ periodRadius B (i + 2) ≤ centralIslandRadius B i t}
  have hS_ne : S.Nonempty := ⟨periodTime B (i + 1), by linarith, (periodRadius_add_two B i).le⟩
  have hS_bdd : BddBelow S := ⟨periodTime B i, fun t ht ↦ by
    by_contra hlt
    have hle := hbef t ht.1 (not_le.mp hlt)
    linarith [ht.2]⟩
  set Ti := periodFinishTime B i
  have hTi_ge : periodTime B i ≤ Ti := le_csInf hS_ne fun t ht ↦ by
    by_contra hlt
    have hle := hbef t ht.1 (not_le.mp hlt)
    linarith [ht.2]
  have hTi_le : Ti ≤ periodTime B (i + 1) :=
    csInf_le hS_bdd ⟨by linarith, (periodRadius_add_two B i).le⟩
  have hTi_after : ∀ ε : ℝ, 0 < ε → periodRadius B (i + 2) ≤ centralIslandRadius B i (Ti + ε) := by
    intro ε hε
    obtain ⟨t, ht_mem, ht_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (show Ti < Ti + ε by linarith)
    exact le_trans ht_mem.2 (centralIslandRadius_mono hp B i ht_mem.1 ht_lt.le)
  have hTi_before : ∀ t : ℝ, 0 ≤ t → t < Ti →
      centralIslandRadius B i t < periodRadius B (i + 2) := by
    intro t ht hlt
    by_contra hge
    have hmem : t ∈ S := ⟨ht, not_lt.mp hge⟩
    have hle : Ti ≤ t := csInf_le hS_bdd hmem
    linarith
  set bi := periodFinishRadius B i
  have hsq_sign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
  have hpos_Ti : B.pos Ti = (-1 : ℝ) ^ i * bi := by
    dsimp only [bi, periodFinishRadius]
    linear_combination -B.pos Ti * hsq_sign
  -- Bounds `r_i ≤ b_i ≤ r_{i+2}` and `T_i ≤ c * b_i`.
  have hbounds : periodRadius B i ≤ bi ∧ bi ≤ periodRadius B (i + 2) ∧ Ti ≤ c * bi := by
    rcases eq_or_lt_of_le hTi_ge with heq | hlt_ti
    · have hbi_eq : bi = periodRadius B i := by
        dsimp only [bi, periodFinishRadius]
        rw [show periodFinishTime B i = Ti from rfl, ← heq, hposi]
        linear_combination periodRadius B i * hsq_sign
      rw [hbi_eq, ← heq]
      exact ⟨le_rfl, hstrict.le, hcr1_i⟩
    · -- For every `ε ∈ (0, (Ti - t_i)/2)`, `|bi - R^i_B(Ti - ε)| ≤ ε`.
      have hclose : ∀ ε : ℝ, 0 < ε → ε < (Ti - periodTime B i) / 2 →
          |bi - centralIslandRadius B i (Ti - ε)| ≤ ε ∧
          periodRadius B i < centralIslandRadius B i (Ti - ε) ∧
          centralIslandRadius B i (Ti - ε) < periodRadius B (i + 2) := by
        intro ε hε hε_small
        have ht_sub_gt : periodTime B i < Ti - ε := by linarith
        have hR_gt : periodRadius B i < centralIslandRadius B i (Ti - ε) := by
          have h1 := haft ((Ti - ε - periodTime B i) / 2) (by linarith)
          have h2 := centralIslandRadius_mono hp B i (by linarith) (by linarith :
            periodTime B i + (Ti - ε - periodTime B i) / 2 ≤ Ti - ε)
          linarith
        have hR_lt : centralIslandRadius B i (Ti - ε) < periodRadius B (i + 2) :=
          hTi_before (Ti - ε) (by linarith) (by linarith)
        have hR_add : periodRadius B (i + 2) ≤ centralIslandRadius B i (Ti + ε) := hTi_after ε hε
        obtain ⟨s, hs_mem, hpos_s⟩ :=
          exists_pos_eq_of_centralIslandRadius_lt hp B i (by linarith) (by linarith)
            (lt_of_lt_of_le hR_lt hR_add)
        have hlip := B.lipschitz_pos Ti s (by linarith) (by linarith [hs_mem.1])
        rw [hpos_Ti, hpos_s, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul] at hlip
        have hts : |Ti - s| ≤ ε := by
          rw [abs_le]; constructor <;> linarith [hs_mem.1, hs_mem.2]
        exact ⟨le_trans hlip hts, hR_gt, hR_lt⟩
      refine ⟨?_, ?_, ?_⟩
      · by_contra hlt'
        push Not at hlt'
        set ε := min ((Ti - periodTime B i) / 4) ((periodRadius B i - bi) / 2)
        have hε : 0 < ε := lt_min (by linarith) (by linarith)
        have hcl := hclose ε hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        have h1 := (abs_le.mp hcl.1).1
        have h2 : ε ≤ (periodRadius B i - bi) / 2 := min_le_right _ _
        linarith [hcl.2.1]
      · by_contra hgt'
        push Not at hgt'
        set ε := min ((Ti - periodTime B i) / 4) ((bi - periodRadius B (i + 2)) / 2)
        have hε : 0 < ε := lt_min (by linarith) (by linarith)
        have hcl := hclose ε hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        have h1 := (abs_le.mp hcl.1).2
        have h2 : ε ≤ (bi - periodRadius B (i + 2)) / 2 := min_le_right _ _
        linarith [hcl.2.2]
      · by_contra hgt'
        push Not at hgt'
        set ε := min ((Ti - periodTime B i) / 4) ((Ti - c * bi) / (2 * (2 * c + 1)))
        have hε : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
        have hcl := hclose ε hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        have hTi_eps_nn : 0 ≤ Ti - ε := by
          have : ε ≤ (Ti - periodTime B i) / 4 := min_le_left _ _
          linarith
        have hR_le : centralIslandRadius B i (Ti - ε) ≤ bi + ε := by
          linarith [(abs_le.mp hcl.1).1]
        obtain ⟨x', hx_ge, hx_le, hnot⟩ :=
          exists_not_explored_of_gt_centralIslandRadius hp B i (t := Ti - ε) hTi_eps_nn hε
        have hR1 : 1 ≤ centralIslandRadius B i (Ti - ε) :=
          one_le_centralIslandRadius hp B i hTi_eps_nn
        have hx_ge1 : 1 ≤ |(-1 : ℝ) ^ i * x'| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by linarith)]
          linarith
        have hle := le_mul_abs_of_not_explored B hc hcrB hx_ge1 hnot
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by linarith)] at hle
        have hcx : c * x' ≤ c * (bi + 2 * ε) := mul_le_mul_of_nonneg_left (by linarith) hc
        have hε_le : ε ≤ (Ti - c * bi) / (2 * (2 * c + 1)) := min_le_right _ _
        have hmul : (2 * c + 1) * ε ≤ (Ti - c * bi) / 2 := by
          have := (le_div_iff₀ (show (0 : ℝ) < 2 * (2 * c + 1) by linarith)).mp hε_le
          linarith
        linarith
  have hret : Ti + bi + periodRadius B (i + 1) ≤ periodTime B (i + 1) := by
    have hlip := B.lipschitz_pos Ti (periodTime B (i + 1)) (by linarith) (by linarith)
    rw [hpos_Ti, hposi1] at hlip
    have hdiff : (-1 : ℝ) ^ i * bi - (-1 : ℝ) ^ (i + 1) * periodRadius B (i + 1) =
        (-1 : ℝ) ^ i * (bi + periodRadius B (i + 1)) := by rw [pow_succ]; ring
    rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by linarith [hbounds.1]), abs_of_nonpos (sub_nonpos.mpr hTi_le)] at hlip
    linarith
  exact ⟨hTi_ge, hTi_le, hTi_after, hbounds.1, hbounds.2.1, hpos_Ti, hbounds.2.2, hret⟩

/-- Telescoping identity for the even-mode `T_i` cumulative crossing bound (holds for all `i`). -/
private lemma telescope_even_bound (r b : ℕ → ℝ) (hr0 : r 0 = 1) (hr1 : r 1 = 1) (p i : ℕ) :
    (2 * (i : ℝ) + 1) +
      ∑ j ∈ Finset.range (i + 1),
        (((p + 1 + i - j : ℕ) : ℝ) * (b j - r j) +
          ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ) * (r (j + 2) - b j)) =
      (p : ℝ) * (r (i + 2) + r (i + 1) - 2) + b i + 2 * ∑ j ∈ Finset.range i, b j := by
  induction i with
  | zero =>
    simp [hr0, hr1]
    ring
  | succ i ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := b)]
    have hlast_if : (if i + 1 < i + 1 then p + (i + 1 - 1 - (i + 1)) else p) = p := by simp
    have hlast_sub : p + 1 + (i + 1) - (i + 1) = p + 1 := by omega
    rw [hlast_if, hlast_sub]
    have hsplit_prev :
        ∑ j ∈ Finset.range (i + 1),
          (((p + 1 + (i + 1) - j : ℕ) : ℝ) * (b j - r j) +
            ((if j < i + 1 then p + (i + 1 - 1 - j) else p : ℕ) : ℝ) * (r (j + 2) - b j)) =
          ∑ j ∈ Finset.range (i + 1),
            (((p + 1 + i - j : ℕ) : ℝ) * (b j - r j) +
              ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ) * (r (j + 2) - b j)) +
            ∑ j ∈ Finset.range (i + 1), (b j - r j) +
            ∑ j ∈ Finset.range i, (r (j + 2) - b j) := by
      rw [Finset.sum_range_succ (f := fun j ↦ b j - r j), Finset.sum_range_succ,
        Finset.sum_range_succ]
      have hmid :
          ∑ j ∈ Finset.range i,
            (((p + 1 + (i + 1) - j : ℕ) : ℝ) * (b j - r j) +
              ((if j < i + 1 then p + (i + 1 - 1 - j) else p : ℕ) : ℝ) * (r (j + 2) - b j)) =
          ∑ j ∈ Finset.range i,
            (((p + 1 + i - j : ℕ) : ℝ) * (b j - r j) +
              ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ) * (r (j + 2) - b j)) +
            ∑ j ∈ Finset.range i, (b j - r j) +
            ∑ j ∈ Finset.range i, (r (j + 2) - b j) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hlt1 : j < i + 1 := by omega
        simp only [hj, hlt1, ↓reduceIte]
        have ha : p + 1 + (i + 1) - j = (p + 1 + i - j) + 1 := by omega
        have hb : p + (i + 1 - 1 - j) = (p + (i - 1 - j)) + 1 := by omega
        rw [ha, hb, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
        ring
      rw [hmid]
      have h1 : i < i + 1 := Nat.lt_succ_self i
      have h2 : ¬ i < i := lt_irrefl i
      have h3 : p + 1 + (i + 1) - i = p + 2 := by omega
      have h4 : p + (i + 1 - 1 - i) = p := by omega
      have h5 : p + 1 + i - i = p + 1 := by omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      push_cast
      ring
    rw [hsplit_prev]
    have hdiff_sum : ∑ j ∈ Finset.range (i + 1), (b j - r j) +
        ∑ j ∈ Finset.range i, (r (j + 2) - b j) = b i + r (i + 1) - 2 := by
      rw [Finset.sum_range_succ (f := fun j ↦ b j - r j)]
      have hpair : ∑ j ∈ Finset.range i, (b j - r j) + ∑ j ∈ Finset.range i, (r (j + 2) - b j) =
          ∑ j ∈ Finset.range i, (r (j + 2) - r j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have htel := sum_radii_diff r hr0 hr1 i
      linarith
    have hi_cast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    have hp_cast : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
    have hidx1 : i + 1 + 1 = i + 2 := by omega
    have hidx2 : i + 1 + 2 = i + 3 := by omega
    rw [hi_cast, hp_cast, hidx1, hidx2]
    linarith

/-- Cumulative crossing-count lower bound on `T_i` for even `p ≥ 2` (holds unconditionally for
every `i : ℕ`, even with arbitrary pre-exploration):
`p (r_{i+2} + r_{i+1} - 2) + b_i + 2 ∑_{j < i} b_j ≤ T_i`. -/
private lemma periodFinishTime_ge_crossing_bound {p : ℕ} (hp : Even p) (hpos : 0 < p)
    (A : SearchAlgorithm p) {c : ℝ} (hc : 0 ≤ c) (hcr : competitiveRatio A ≤ ENNReal.ofReal c)
    (i : ℕ) :
    let B := normalizeSide A
    (p : ℝ) * (periodRadius B (i + 2) + periodRadius B (i + 1) - 2) +
      periodFinishRadius B i + 2 * ∑ j ∈ Finset.range i, periodFinishRadius B j ≤
      periodFinishTime B i := by
  dsimp only
  set B := normalizeSide A
  obtain ⟨_, hinv⟩ := period_invariants hpos A hc hcr
  have hfp := periodFinish_props hpos A hc hcr
  set r := periodRadius B
  set T := periodFinishTime B
  set b := periodFinishRadius B
  have hr_step : ∀ k, r k < r (k + 2) := fun k ↦ (hinv k).2.2.1
  have hr_ge1 : ∀ k, 1 ≤ r k := fun k ↦ (hinv k).2.1
  have hT_ge1 : ∀ k, 1 ≤ T k := fun k ↦ le_trans (hinv k).1 (hfp k).1
  have hb_lo : ∀ k, r k ≤ b k := fun k ↦ (hfp k).2.2.2.1
  have hb_hi : ∀ k, b k ≤ r (k + 2) := fun k ↦ (hfp k).2.2.2.2.1
  have hb_ge1 : ∀ k, 1 ≤ b k := fun k ↦ le_trans (hr_ge1 k) (hb_lo k)
  have hpos_T : ∀ k, B.pos (T k) = (-1 : ℝ) ^ k * b k := fun k ↦ (hfp k).2.2.2.2.2.1
  have hT_gap : ∀ k, T k + b k + r (k + 1) ≤ T (k + 1) := fun k ↦
    le_trans (hfp k).2.2.2.2.2.2.2 (hfp (k + 1)).1
  have hT_mono : Monotone T := monotone_nat_of_le_succ fun k ↦ by
    linarith [hT_gap k, hb_ge1 k, hr_ge1 (k + 1)]
  -- Prove the crossing bound up to `O(ε)` for every `ε ∈ (0, 1/4)`, then let `ε → 0`.
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      (2 * (i : ℝ) + 1) +
        ∑ j ∈ Finset.range (i + 1),
          (((p + 1 + i - j : ℕ) : ℝ) * (b j - r j) +
            ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ) * (r (j + 2) - b j)) -
        (8 * ((p + i + 2 : ℕ) : ℝ) * ((i : ℝ) + 3) + 1) * ε ≤ T i := by
    intro ε hε hε4
    set H : ℝ := T i + 1
    have hH : 0 < H := by dsimp only [H]; linarith [hT_ge1 i]
    obtain ⟨D, hDpos, hDup, _⟩ := B.approximable H (ε / 2) hH (by linarith)
    let τ : ℕ → ℝ := fun k ↦ match k with
      | 0 => 0
      | k + 1 => T k + ε
    have hτ0 : τ 0 = 0 := rfl
    have hτ_mono : ∀ k, τ k ≤ τ (k + 1) := by
      intro k
      cases k with
      | zero => dsimp only [τ]; linarith [hT_ge1 0]
      | succ k => dsimp only [τ]; linarith [hT_gap k, hb_ge1 k, hr_ge1 (k + 1)]
    set L := D.multiSlice τ hτ0.ge hτ_mono (i + 1)
    set F := segEndpoints L
    have hL_dur : totalDuration L = T i + ε := by
      dsimp only [L]
      rw [D.totalDuration_multiSlice τ hτ0.ge hτ_mono (i + 1), hτ0, sub_zero]
    have hpos_err : ∀ k ≤ i, |D.pos (τ (k + 1)) - (-1 : ℝ) ^ k * b k| ≤ 2 * ε := by
      intro k hk
      have hTk_le : T k ≤ H := by dsimp only [H]; linarith [hT_mono hk]
      have h1 : |D.pos (T k) - B.pos (T k)| ≤ ε / 2 := hDpos (T k) (by linarith [hT_ge1 k]) hTk_le
      have h2 : |D.pos (T k + ε) - D.pos (T k)| ≤ ε := by
        have hlip := D.lipschitz_pos (t₁ := T k + ε) (t₂ := T k)
          (by linarith [hT_ge1 k]) (by linarith [hT_ge1 k])
        rw [add_sub_cancel_left, abs_of_pos hε] at hlip
        exact hlip
      rw [hpos_T k] at h1
      dsimp only [τ]
      have htri : |D.pos (T k + ε) - (-1 : ℝ) ^ k * b k| ≤
          |D.pos (T k + ε) - D.pos (T k)| + |D.pos (T k) - (-1 : ℝ) ^ k * b k| := by
        have hEq : D.pos (T k + ε) - (-1 : ℝ) ^ k * b k =
            (D.pos (T k + ε) - D.pos (T k)) + (D.pos (T k) - (-1 : ℝ) ^ k * b k) := by ring
        rw [hEq]
        exact abs_add_le _ _
      linarith
    have hpos_even : ∀ k ≤ i, Even k → b k - 2 * ε ≤ D.pos (τ (k + 1)) := by
      intro k hk ⟨s, hs⟩
      have he := hpos_err k hk
      have hp1 : (-1 : ℝ) ^ k = 1 := by subst hs; simp [← two_mul, pow_mul]
      rw [hp1, one_mul, abs_le] at he
      linarith
    have hpos_odd : ∀ k ≤ i, Odd k → D.pos (τ (k + 1)) ≤ -(b k - 2 * ε) := by
      intro k hk ⟨s, hs⟩
      have he := hpos_err k hk
      have hp1 : (-1 : ℝ) ^ k = -1 := by subst hs; simp [pow_succ, pow_mul]
      rw [hp1, neg_one_mul, abs_le] at he
      linarith
    have hpos0 : D.pos (τ 0) = 0 := by rw [hτ0, D.pos_zero]
    -- Every `x = (-1)^j u` with `u < r (j + 2)` is explored by `D` at `τ (j + 1) = T j + ε`.
    have hDexp_at : ∀ j ≤ i, ∀ u : ℝ, 0 ≤ u → u < r (j + 2) →
        D.explored ((-1 : ℝ) ^ j * u) (τ (j + 1)) := by
      intro j hj u hu0 hu_lt
      have hBexp : B.explored ((-1 : ℝ) ^ j * u) (T j + ε / 2) :=
        explored_of_lt_centralIslandRadius hpos B j (by linarith [hT_ge1 j]) hu0
          (lt_of_lt_of_le hu_lt ((hfp j).2.2.1 (ε / 2) (by linarith)))
      have hleH : T j + ε / 2 ≤ H := by dsimp only [H]; linarith [hT_mono hj]
      have h := hDup (T j + ε / 2) ((-1 : ℝ) ^ j * u) (by linarith [hT_ge1 j]) hleH hBexp
      have hEq : T j + ε / 2 + ε / 2 = τ (j + 1) := by dsimp only [τ]; ring
      rwa [hEq] at h
    -- Helper: slice `k ∈ [1, i]` crosses `x ∈ (-1 + 2ε, 1 - 2ε)`.
    have hinner_slice : ∀ k, 1 ≤ k → k ≤ i → ∀ x, -(1 - 2 * ε) < x → x < 1 - 2 * ε →
        x ∉ F →
        1 ≤ crossingCount (D.slice (τ k) (τ (k + 1))
          (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le k))) (hτ_mono k)) x := by
      intro k hk1 hki x hx1 hx2 hxF
      have hout : x ∉ segEndpoints (D.slice (τ k) (τ (k + 1))
          (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le k))) (hτ_mono k)) :=
        fun hmem ↦ hxF (D.segEndpoints_slice_subset_multiSlice τ hτ0.ge hτ_mono (by omega) hmem)
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      apply one_le_crossingCount_slice_of_between D _ (hτ_mono (k' + 1)) _ _ hout
      · rcases Nat.even_or_odd k' with hev | hodd
        · have hodd' : Odd (k' + 1) := by obtain ⟨s, hs⟩ := hev; exact ⟨s, by omega⟩
          have hb := hpos_odd (k' + 1) (by omega) hodd'
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hb_ge1 (k' + 1)])
        · have ha := hpos_odd k' (by omega) hodd
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hb_ge1 k'])
      · rcases Nat.even_or_odd k' with hev | hodd
        · have ha := hpos_even k' (by omega) hev
          exact lt_of_lt_of_le (by linarith [hb_ge1 k']) (le_max_left _ _)
        · have hev' : Even (k' + 1) := by obtain ⟨s, hs⟩ := hodd; exact ⟨s + 1, by omega⟩
          have hb := hpos_even (k' + 1) (by omega) hev'
          exact lt_of_lt_of_le (by linarith [hb_ge1 (k' + 1)]) (le_max_right _ _)
    -- Helper: suffix slice `k ∈ [j + 1, i + 1)` crosses `(-1)^j u` when `u < r (j + 2) - 2ε`
    -- (and for `k = j + 1`, we only need `u < b j - 2ε`).
    have hsuf_slice : ∀ j ≤ i, ∀ k, j + 1 ≤ k → k ≤ i → ∀ u : ℝ,
        1 < u → u < r (j + 2) - 2 * ε → (k = j + 1 → u < b j - 2 * ε) →
        ((-1 : ℝ) ^ j * u) ∉ F →
        1 ≤ crossingCount (D.slice (τ k) (τ (k + 1))
          (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le k))) (hτ_mono k))
          ((-1 : ℝ) ^ j * u) := by
      intro j hj k hk1 hki u hu1 hu2 hkb hxF
      set x : ℝ := (-1 : ℝ) ^ j * u
      have hout_k : x ∉ segEndpoints (D.slice (τ k) (τ (k + 1))
          (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le k))) (hτ_mono k)) :=
        fun hmem ↦ hxF (D.segEndpoints_slice_subset_multiSlice τ hτ0.ge hτ_mono (by omega) hmem)
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      -- For `k' ≥ j`: if `k' = j` use `u < b j - 2ε`; else use `b k' ≥ r (j + 2)`.
      have hge_same : ∀ l, j ≤ l → l % 2 = j % 2 → (l = j → u < b j - 2 * ε) →
          u < b l - 2 * ε := by
        intro l hjl hpar hlj
        rcases eq_or_lt_of_le hjl with rfl | hlt
        · exact hlj rfl
        · have hge2 : j + 2 ≤ l := by omega
          have hr_le : r (j + 2) ≤ r l :=
            periodRadius_le_of_same_parity hr_step hge2 (by omega)
          linarith [hb_lo l]
      apply one_le_crossingCount_slice_of_between D _ (hτ_mono (k' + 1)) _ _ hout_k
      · rcases Nat.even_or_odd j with hevj | hoddj
        · have hx_eq : x = u := by
            dsimp only [x]; obtain ⟨s, hs⟩ := hevj; subst hs; simp [← two_mul, pow_mul]
          rw [hx_eq]
          rcases Nat.even_or_odd k' with hevk | hoddk
          · have hoddk' : Odd (k' + 1) := by obtain ⟨s, hs⟩ := hevk; exact ⟨s, by omega⟩
            have hb := hpos_odd (k' + 1) (by omega) hoddk'
            exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hb_ge1 (k' + 1)])
          · have ha := hpos_odd k' (by omega) hoddk
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hb_ge1 k'])
        · have hx_eq : x = -u := by
            dsimp only [x]; obtain ⟨s, hs⟩ := hoddj; subst hs; simp [pow_succ, pow_mul]
          rw [hx_eq]
          rcases Nat.even_or_odd k' with hevk | hoddk
          · have hoddk' : Odd (k' + 1) := by obtain ⟨s, hs⟩ := hevk; exact ⟨s, by omega⟩
            have hb := hpos_odd (k' + 1) (by omega) hoddk'
            have hu_b := hge_same (k' + 1) (by omega)
              (by obtain ⟨s1, h1⟩ := hoddj; obtain ⟨s2, h2⟩ := hoddk'; omega) (by omega)
            exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
          · have ha := hpos_odd k' (by omega) hoddk
            have hu_b := hge_same k' (by omega)
              (by obtain ⟨s1, h1⟩ := hoddj; obtain ⟨s2, h2⟩ := hoddk; omega)
              (fun h ↦ hkb (by omega))
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · rcases Nat.even_or_odd j with hevj | hoddj
        · have hx_eq : x = u := by
            dsimp only [x]; obtain ⟨s, hs⟩ := hevj; subst hs; simp [← two_mul, pow_mul]
          rw [hx_eq]
          rcases Nat.even_or_odd k' with hevk | hoddk
          · have ha := hpos_even k' (by omega) hevk
            have hu_b := hge_same k' (by omega)
              (by obtain ⟨s1, h1⟩ := hevj; obtain ⟨s2, h2⟩ := hevk; omega) (fun h ↦ hkb (by omega))
            exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
          · have hevk' : Even (k' + 1) := by obtain ⟨s, hs⟩ := hoddk; exact ⟨s + 1, by omega⟩
            have hb := hpos_even (k' + 1) (by omega) hevk'
            have hu_b := hge_same (k' + 1) (by omega)
              (by obtain ⟨s1, h1⟩ := hevj; obtain ⟨s2, h2⟩ := hevk'; omega) (by omega)
            exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
        · have hx_eq : x = -u := by
            dsimp only [x]; obtain ⟨s, hs⟩ := hoddj; subst hs; simp [pow_succ, pow_mul]
          rw [hx_eq]
          rcases Nat.even_or_odd k' with hevk | hoddk
          · have ha := hpos_even k' (by omega) hevk
            exact lt_of_lt_of_le (by linarith [hb_ge1 k']) (le_max_left _ _)
          · have hevk' : Even (k' + 1) := by obtain ⟨s, hs⟩ := hoddk; exact ⟨s + 1, by omega⟩
            have hb := hpos_even (k' + 1) (by omega) hevk'
            exact lt_of_lt_of_le (by linarith [hb_ge1 (k' + 1)]) (le_max_right _ _)
    -- Crossing bound on `I_j = (r_j + 2ε, b_j - 2ε)`: weight `p + 1 + (i - j)`.
    have hI_cross : ∀ j ≤ i, ∀ u : ℝ, r j + 2 * ε < u → u < b j - 2 * ε →
        ((-1 : ℝ) ^ j * u) ∉ F →
        p + 1 + i - j ≤ crossingCount L ((-1 : ℝ) ^ j * u) := by
      intro j hj u hu1 hu2 hxF
      set x : ℝ := (-1 : ℝ) ^ j * u
      have hu_gt1 : 1 < u := by linarith [hr_ge1 j]
      have hu_lt_r : u < r (j + 2) - 2 * ε := by linarith [hb_hi j]
      have habs_x : |x| = u := by
        dsimp only [x]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by linarith)]
      have hdecomp := D.crossingCount_multiSlice_ge_prefix_add_sum τ hτ0.ge hτ_mono
        (show j + 1 ≤ i + 1 by omega) x
      have hout_pref : x ∉ segEndpoints (D.multiSlice τ hτ0.ge hτ_mono (j + 1)) := fun hm ↦
        hxF (D.segEndpoints_multiSlice_mono τ hτ0.ge hτ_mono (by omega) hm)
      have hp_le : p ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (j + 1)) x :=
        D.p_le_crossingCount_multiSlice_of_explored τ hτ0 hτ_mono (j + 1)
          (by rw [habs_x]; linarith) (hDexp_at j hj u (by linarith) (by linarith)) hout_pref
      have hchain_pref : IsChain (D.multiSlice τ hτ0.ge hτ_mono (j + 1)) 0 (D.pos (τ (j + 1))) := by
        have hc' := D.isChain_multiSlice τ hτ0.ge hτ_mono (j + 1)
        rwa [hpos0] at hc'
      have hodd_pref : Odd (crossingCount (D.multiSlice τ hτ0.ge hτ_mono (j + 1)) x) := by
        rw [odd_crossingCount_iff hchain_pref hout_pref]
        rcases Nat.even_or_odd j with hev | hodd
        · have hx_eq : x = u := by
            dsimp only [x]; obtain ⟨s, hs⟩ := hev; subst hs; simp [← two_mul, pow_mul]
          rw [hx_eq]
          have hpos_j := hpos_even j hj hev
          exact ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith),
            lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
        · have hx_eq : x = -u := by
            dsimp only [x]; obtain ⟨s, hs⟩ := hodd; subst hs; simp [pow_succ, pow_mul]
          rw [hx_eq]
          have hpos_j := hpos_odd j hj hodd
          exact ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
            lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩
      have hpref_ge : p + 1 ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (j + 1)) x := by
        obtain ⟨a, ha⟩ := hp; obtain ⟨k, hk⟩ := hodd_pref; omega
      have hsuf_ge : i - j ≤ ∑ k ∈ Finset.Ico (j + 1) (i + 1),
          crossingCount (D.slice (τ k) (τ (k + 1))
            (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le k))) (hτ_mono k)) x := by
        calc
          i - j = ∑ _k ∈ Finset.Ico (j + 1) (i + 1), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            exact hsuf_slice j hj k hk.1 (by omega) u hu_gt1 hu_lt_r (fun _ ↦ hu2) hxF
      change p + 1 + i - j ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (i + 1)) x
      rw [hdecomp]
      omega
    -- Crossing bound on `O_j = (b_j + 2ε, r_{j+2} - 2ε)`: `p + (i - 1 - j)` if `j < i`, else `p`.
    have hO_cross : ∀ j ≤ i, ∀ u : ℝ, b j + 2 * ε < u → u < r (j + 2) - 2 * ε →
        ((-1 : ℝ) ^ j * u) ∉ F →
        (if j < i then p + (i - 1 - j) else p) ≤ crossingCount L ((-1 : ℝ) ^ j * u) := by
      intro j hj u hu1 hu2 hxF
      set x : ℝ := (-1 : ℝ) ^ j * u
      have hu_gt1 : 1 < u := by linarith [hb_ge1 j]
      have habs_x : |x| = u := by
        dsimp only [x]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by linarith)]
      have hout_pref : x ∉ segEndpoints (D.multiSlice τ hτ0.ge hτ_mono (j + 1)) := fun hm ↦
        hxF (D.segEndpoints_multiSlice_mono τ hτ0.ge hτ_mono (by omega) hm)
      have hp_le : p ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (j + 1)) x :=
        D.p_le_crossingCount_multiSlice_of_explored τ hτ0 hτ_mono (j + 1)
          (by rw [habs_x]; linarith) (hDexp_at j hj u (by linarith) (by linarith)) hout_pref
      split_ifs with hlt
      · have hdecomp := D.crossingCount_multiSlice_ge_prefix_add_sum τ hτ0.ge hτ_mono
          (show j + 2 ≤ i + 1 by omega) x
        have hdecomp1 := D.crossingCount_multiSlice_ge_prefix_add_sum τ hτ0.ge hτ_mono
          (show j + 1 ≤ j + 2 by omega) x
        have hsuf_ge : i - 1 - j ≤ ∑ k ∈ Finset.Ico (j + 2) (i + 1),
            crossingCount (D.slice (τ k) (τ (k + 1))
              (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le k)))
              (hτ_mono k)) x := by
          calc
            i - 1 - j = ∑ _k ∈ Finset.Ico (j + 2) (i + 1), 1 := by simp; omega
            _ ≤ _ := Finset.sum_le_sum fun k hk ↦ by
              rw [Finset.mem_Ico] at hk
              exact hsuf_slice j hj k (by omega) (by omega) u hu_gt1 hu2 (fun h ↦ by omega) hxF
        change p + (i - 1 - j) ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (i + 1)) x
        rw [hdecomp, hdecomp1]
        omega
      · have hdecomp := D.crossingCount_multiSlice_ge_prefix_add_sum τ hτ0.ge hτ_mono
          (show j + 1 ≤ i + 1 by omega) x
        change p ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (i + 1)) x
        rw [hdecomp]
        omega
    -- Pack all inner + `(I_j, O_j)` intervals on both sides via two-sided interval packing.
    let nP : ℕ := 2 * (i / 2 + 1) + 1
    let nN : ℕ := 2 * ((i + 1) / 2) + 1
    let loSide : ℕ → ℕ → ℝ := fun off k ↦
      if k = 0 then 0
      else if Odd k then r (2 * ((k - 1) / 2) + off) + 2 * ε
      else b (2 * ((k - 1) / 2) + off) + 2 * ε
    let hiSide : ℕ → ℕ → ℝ := fun off k ↦
      if k = 0 then 1 - 2 * ε
      else if Odd k then
        max (r (2 * ((k - 1) / 2) + off) + 2 * ε) (b (2 * ((k - 1) / 2) + off) - 2 * ε)
      else
        max (b (2 * ((k - 1) / 2) + off) + 2 * ε) (r (2 * ((k - 1) / 2) + off + 2) - 2 * ε)
    let wSide : ℕ → ℕ → ℕ → ℕ := fun off w0 k ↦
      if k = 0 then w0
      else if Odd k then p + 1 + i - (2 * ((k - 1) / 2) + off)
      else
        let j := 2 * ((k - 1) / 2) + off
        if j < i then p + (i - 1 - j) else p
    have hside_lo_hi : ∀ off k, 0 ≤ loSide off k ∧ loSide off k ≤ hiSide off k := by
      intro off k
      dsimp only [loSide, hiSide]
      split_ifs with h0 hodd
      · constructor <;> linarith
      · exact ⟨by linarith [hr_ge1 (2 * ((k - 1) / 2) + off)], le_max_left _ _⟩
      · exact ⟨by linarith [hb_ge1 (2 * ((k - 1) / 2) + off)], le_max_left _ _⟩
    have hside_ord : ∀ off (hoff : off ≤ 1) k, hiSide off k ≤ loSide off (k + 1) := by
      intro off hoff k
      dsimp only [hiSide, loSide]
      by_cases h0 : k = 0
      · subst h0
        have hodd1 : Odd (1 : ℕ) := ⟨0, rfl⟩
        simp only [↓reduceIte, one_ne_zero, hodd1, Nat.sub_self, Nat.zero_div, mul_zero, zero_add]
        have hr_off : r off = 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl
          · exact periodRadius_zero B
          · exact periodRadius_one B
        linarith
      · have hsucc0 : k + 1 ≠ 0 := by omega
        by_cases hodd : Odd k
        · have hnot_odd : ¬ Odd (k + 1) := by obtain ⟨s, hs⟩ := hodd; intro ⟨t, ht⟩; omega
          have hdiv : (k + 1 - 1) / 2 = (k - 1) / 2 := by obtain ⟨s, hs⟩ := hodd; omega
          simp only [h0, hsucc0, hodd, hnot_odd, ↓reduceIte, hdiv]
          exact max_le (by linarith [hb_lo (2 * ((k - 1) / 2) + off)]) (by linarith)
        · have hodd' : Odd (k + 1) := by
            have hev := Nat.not_odd_iff_even.mp hodd
            obtain ⟨s, hs⟩ := hev; exact ⟨s, by omega⟩
          have hdiv : 2 * ((k + 1 - 1) / 2) + off = 2 * ((k - 1) / 2) + off + 2 := by
            have hev := Nat.not_odd_iff_even.mp hodd
            obtain ⟨s, hs⟩ := hev; omega
          simp only [h0, hsucc0, hodd, hodd', ↓reduceIte, hdiv]
          exact max_le (by linarith [hb_hi (2 * ((k - 1) / 2) + off)]) (by linarith)
    have hpack := sum_pos_and_neg_intervals_le_totalDuration L F (Finset.Subset.refl F)
      nN nP (loSide 1) (hiSide 1) (loSide 0) (hiSide 0) (wSide 1 i) (wSide 0 (i + 1))
      (fun k _ ↦ hside_lo_hi 1 k)
      (fun k _ ↦ hside_ord 1 le_rfl k)
      (fun k _ ↦ hside_lo_hi 0 k)
      (fun k _ ↦ hside_ord 0 (Nat.zero_le 1) k)
      (fun k hk x hx1 hx2 hxF ↦ by
        dsimp only [loSide, hiSide, wSide] at hx1 hx2 ⊢
        by_cases h0 : k = 0
        · simp only [h0, ↓reduceIte] at hx1 hx2 ⊢
          have hdec := D.crossingCount_multiSlice_ge_prefix_add_sum τ hτ0.ge hτ_mono
            (show 1 ≤ i + 1 by omega) x
          change i ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (i + 1)) x
          rw [hdec]
          have hsum : i ≤ ∑ j ∈ Finset.Ico 1 (i + 1),
              crossingCount (D.slice (τ j) (τ (j + 1))
                (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le j)))
                (hτ_mono j)) x := by
            calc
              i = ∑ _j ∈ Finset.Ico 1 (i + 1), 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun j hj ↦ by
                rw [Finset.mem_Ico] at hj
                exact hinner_slice j hj.1 (by omega) x hx1 (by linarith) hxF
          omega
        · set s := (k - 1) / 2
          have hj_le : 2 * s + 1 ≤ i := by omega
          have hx_eq : (-1 : ℝ) ^ (2 * s + 1) * (-x) = x := by simp [pow_succ, pow_mul]
          by_cases hodd : Odd k
          · simp only [h0, hodd, ↓reduceIte] at hx1 hx2 ⊢
            have hu1 : r (2 * s + 1) + 2 * ε < -x := by linarith
            have hu_max : -x < max (r (2 * s + 1) + 2 * ε) (b (2 * s + 1) - 2 * ε) := by linarith
            have hu2 : -x < b (2 * s + 1) - 2 * ε :=
              (lt_max_iff.mp hu_max).resolve_left (not_lt.mpr hu1.le)
            have h := hI_cross (2 * s + 1) hj_le (-x) hu1 hu2 (by rwa [hx_eq])
            rwa [hx_eq] at h
          · simp only [h0, hodd, ↓reduceIte] at hx1 hx2 ⊢
            have hu1 : b (2 * s + 1) + 2 * ε < -x := by linarith
            have hu2 : -x < r (2 * s + 1 + 2) - 2 * ε :=
              (lt_max_iff.mp
                (by linarith :
                  -x < max (b (2 * s + 1) + 2 * ε) (r (2 * s + 1 + 2) - 2 * ε))).resolve_left
                (not_lt.mpr hu1.le)
            have h := hO_cross (2 * s + 1) hj_le (-x) hu1 hu2 (by rwa [hx_eq])
            rwa [hx_eq] at h)
      (fun k hk x hx1 hx2 hxF ↦ by
        dsimp only [loSide, hiSide, wSide] at hx1 hx2 ⊢
        by_cases h0 : k = 0
        · simp only [h0, ↓reduceIte] at hx1 hx2 ⊢
          have hdec := D.crossingCount_multiSlice_ge_prefix_add_sum τ hτ0.ge hτ_mono
            (show 1 ≤ i + 1 by omega) x
          change i + 1 ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (i + 1)) x
          rw [hdec]
          have h0_cross : 1 ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono 1) x := by
            have hchain0 : IsChain (D.multiSlice τ hτ0.ge hτ_mono 1) 0 (D.pos (τ 1)) := by
              have hc' := D.isChain_multiSlice τ hτ0.ge hτ_mono 1
              rwa [hpos0] at hc'
            have hout0 : x ∉ segEndpoints (D.multiSlice τ hτ0.ge hτ_mono 1) := fun hm ↦
              hxF (D.segEndpoints_multiSlice_mono τ hτ0.ge hτ_mono (by omega) hm)
            have hpos0' := hpos_even 0 (Nat.zero_le i) ⟨0, rfl⟩
            have hodd0 : Odd (crossingCount (D.multiSlice τ hτ0.ge hτ_mono 1) x) :=
              (odd_crossingCount_iff hchain0 hout0).mpr
                ⟨lt_of_le_of_lt (min_le_left _ _) hx1,
                  lt_of_lt_of_le (by linarith [hb_ge1 0]) (le_max_right _ _)⟩
            obtain ⟨z, hz⟩ := hodd0; omega
          have hsum : i ≤ ∑ j ∈ Finset.Ico 1 (i + 1),
              crossingCount (D.slice (τ j) (τ (j + 1))
                (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le j)))
                (hτ_mono j)) x := by
            calc
              i = ∑ _j ∈ Finset.Ico 1 (i + 1), 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun j hj ↦ by
                rw [Finset.mem_Ico] at hj
                exact hinner_slice j hj.1 (by omega) x (by linarith) hx2 hxF
          omega
        · set s := (k - 1) / 2
          have hj_le : 2 * s ≤ i := by omega
          have hx_eq : (-1 : ℝ) ^ (2 * s) * x = x := by simp [pow_mul]
          by_cases hodd : Odd k
          · simp only [h0, hodd, ↓reduceIte, add_zero] at hx1 hx2 ⊢
            have hu1 : r (2 * s) + 2 * ε < x := hx1
            have hu2 : x < b (2 * s) - 2 * ε :=
              (lt_max_iff.mp hx2).resolve_left (not_lt.mpr hu1.le)
            have h := hI_cross (2 * s) hj_le x hu1 hu2 (by rwa [hx_eq])
            rwa [hx_eq] at h
          · simp only [h0, hodd, ↓reduceIte, add_zero] at hx1 hx2 ⊢
            have hu1 : b (2 * s) + 2 * ε < x := hx1
            have hu2 : x < r (2 * s + 2) - 2 * ε :=
              (lt_max_iff.mp hx2).resolve_left (not_lt.mpr hu1.le)
            have h := hO_cross (2 * s) hj_le x hu1 hu2 (by rwa [hx_eq])
            rwa [hx_eq] at h)
    -- Lower bound the LHS of `hpack` and combine even + odd indices.
    rw [hL_dur] at hpack
    let term : ℕ → ℝ := fun j ↦
      ((p + 1 + i - j : ℕ) : ℝ) * (b j - r j - 4 * ε) +
        ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ) * (r (j + 2) - b j - 4 * ε)
    have hside_lower : ∀ (off w0 N : ℕ),
        (w0 : ℝ) * (1 - 2 * ε) + ∑ s ∈ Finset.range N, term (2 * s + off) ≤
          ∑ k ∈ Finset.range (2 * N + 1),
            (wSide off w0 k : ℝ) * (hiSide off k - loSide off k) := by
      intro off w0 N
      rw [sum_range_two_mul_add_one]
      have h0_eq :
          (wSide off w0 0 : ℝ) * (hiSide off 0 - loSide off 0) = (w0 : ℝ) * (1 - 2 * ε) := by
        simp [wSide, hiSide, loSide]
      rw [h0_eq]
      refine add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ ?_)
      have hodd1 : Odd (2 * s + 1) := ⟨s, rfl⟩
      have hnot_odd2 : ¬ Odd (2 * s + 2) := by intro ⟨t, ht⟩; omega
      have hdiv1 : (2 * s + 1 - 1) / 2 = s := by omega
      have hdiv2 : (2 * s + 2 - 1) / 2 = s := by omega
      have hne1 : 2 * s + 1 ≠ 0 := by omega
      have hne2 : 2 * s + 2 ≠ 0 := by omega
      dsimp only [wSide, hiSide, loSide, term]
      simp only [hne1, hne2, hodd1, hnot_odd2, hdiv1, hdiv2, ↓reduceIte]
      have h1 : b (2 * s + off) - r (2 * s + off) - 4 * ε ≤
          max (r (2 * s + off) + 2 * ε) (b (2 * s + off) - 2 * ε) - (r (2 * s + off) + 2 * ε) := by
        linarith [le_max_right (r (2 * s + off) + 2 * ε) (b (2 * s + off) - 2 * ε)]
      have h2 : r (2 * s + off + 2) - b (2 * s + off) - 4 * ε ≤
          max (b (2 * s + off) + 2 * ε) (r (2 * s + off + 2) - 2 * ε) -
            (b (2 * s + off) + 2 * ε) := by
        linarith [le_max_right (b (2 * s + off) + 2 * ε) (r (2 * s + off + 2) - 2 * ε)]
      exact add_le_add
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have hlowN := hside_lower 1 i ((i + 1) / 2)
    have hlowP := hside_lower 0 (i + 1) (i / 2 + 1)
    simp only [add_zero] at hlowP
    have hcomb := sum_even_add_sum_odd term i
    have hterm_split :
        ∑ j ∈ Finset.range (i + 1), term j =
          ∑ j ∈ Finset.range (i + 1),
            (((p + 1 + i - j : ℕ) : ℝ) * (b j - r j) +
              ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ) * (r (j + 2) - b j)) -
          4 * ε * ∑ j ∈ Finset.range (i + 1),
            (((p + 1 + i - j : ℕ) : ℝ) + ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ)) := by
      have ht : ∀ j, term j =
          (((p + 1 + i - j : ℕ) : ℝ) * (b j - r j) +
            ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ) * (r (j + 2) - b j)) -
          4 * ε * (((p + 1 + i - j : ℕ) : ℝ) +
            ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ)) := fun j ↦ by
        dsimp only [term]; ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have herr_sum :
        ∑ j ∈ Finset.range (i + 1),
          (((p + 1 + i - j : ℕ) : ℝ) + ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ)) ≤
        2 * ((p + i + 2 : ℕ) : ℝ) * ((i : ℝ) + 1) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (i + 1), (2 * ((p + i + 2 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have ha : ((p + 1 + i - j : ℕ) : ℝ) ≤ ((p + i + 2 : ℕ) : ℝ) := by
            exact_mod_cast (show p + 1 + i - j ≤ p + i + 2 by omega)
          have hb : ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ) ≤
              ((p + i + 2 : ℕ) : ℝ) := by
            split_ifs <;> exact_mod_cast (by omega)
          linarith
        _ = ((i + 1 : ℕ) : ℝ) * (2 * ((p + i + 2 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = 2 * ((p + i + 2 : ℕ) : ℝ) * ((i : ℝ) + 1) := by push_cast; ring
    have hinner_err :
        (i : ℝ) * (1 - 2 * ε) + ((i + 1 : ℕ) : ℝ) * (1 - 2 * ε) ≥
          (2 * (i : ℝ) + 1) - 8 * ((p + i + 2 : ℕ) : ℝ) * 2 * ε := by
      have h1 : (i : ℝ) + ((i + 1 : ℕ) : ℝ) = 2 * (i : ℝ) + 1 := by push_cast; ring
      have h2 : 2 * (i : ℝ) + 1 ≤ 8 * ((p + i + 2 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    nlinarith
  -- Conclude by letting `ε → 0` and applying `telescope_even_bound`.
  change (p : ℝ) * (r (i + 2) + r (i + 1) - 2) + b i + 2 * ∑ j ∈ Finset.range i, b j ≤ T i
  rw [← telescope_even_bound r b (periodRadius_zero B) (periodRadius_one B) p i]
  by_contra hgt
  push Not at hgt
  set K : ℝ := 8 * ((p + i + 2 : ℕ) : ℝ) * ((i : ℝ) + 3) + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  set gap : ℝ := (2 * (i : ℝ) + 1) +
    ∑ j ∈ Finset.range (i + 1),
      (((p + 1 + i - j : ℕ) : ℝ) * (b j - r j) +
        ((if j < i then p + (i - 1 - j) else p : ℕ) : ℝ) * (r (j + 2) - b j)) - T i
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  set ε : ℝ := min (1 / 8) (gap / (2 * K))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hgap (by linarith))
  have hε4 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hKε : K * ε ≤ gap / 2 := by
    have hle : ε ≤ gap / (2 * K) := min_le_right _ _
    have := (le_div_iff₀ (show 0 < 2 * K by linarith)).mp hle
    linarith
  have hb := hbound_eps ε hε hε4
  dsimp only [K, gap] at hKε ⊢
  linarith

/-- **Theorem 4** (`thm:even_lowbound`, `main.tex:658-660`): for even `p ≥ 2`, no algorithm
achieves competitive ratio strictly below `evenOptCR p` (the unique root `c^*` of `D_p(c) = 0`
in `[2p + 1 + √(8p), ∞)`). -/
theorem even_lowbound {p : ℕ} (hp : Even p) (hpos : 0 < p) (A : SearchAlgorithm p) :
    ENNReal.ofReal (evenOptCR p) ≤ competitiveRatio A := by
  have hp1 : 1 ≤ p := hpos
  have hp2 : 2 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  by_contra hlt
  push Not at hlt
  have hcr_ne_top : competitiveRatio A ≠ ⊤ := ne_top_of_lt hlt
  set c₀ : ℝ := (competitiveRatio A).toReal
  have hc₀_nn : 0 ≤ c₀ := ENNReal.toReal_nonneg
  have hc₀_eq : ENNReal.ofReal c₀ = competitiveRatio A := ENNReal.ofReal_toReal hcr_ne_top
  have hC_ge : 2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ)) ≤ evenOptCR p := evenOptCR_ge_lower hp1
  have hC_pos : 0 < evenOptCR p := by linarith [Real.sqrt_nonneg (8 * (p : ℝ))]
  have hc₀_lt : c₀ < evenOptCR p := by
    rw [← hc₀_eq] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).mp hlt
  -- Raise `c₀` into `[2p + 1 + √(8p), evenOptCR p)` so `D_p(c) < 0` and `c > p + 1` automatically.
  set c : ℝ := max c₀ (2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ)))
  have hc_ge_c0 : c₀ ≤ c := le_max_left _ _
  have hc_lo : 2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ)) ≤ c := le_max_right _ _
  have hc_lt : c < evenOptCR p := by
    dsimp only [c]
    refine max_lt hc₀_lt ?_
    exact lt_of_le_of_ne hC_ge fun heq ↦ by
      have h0 := discrimPoly_evenOptCR hp1
      rw [← heq] at h0
      linarith [discrimPoly_at_lower_neg hp1]
  have hc_gt_p1 : (p : ℝ) + 1 < c := by linarith [Real.sqrt_nonneg (8 * (p : ℝ))]
  have hc_gt2 : 2 < c := by linarith
  have hc_nn : 0 ≤ c := by linarith
  have hcr : competitiveRatio A ≤ ENNReal.ofReal c := hc₀_eq ▸ ENNReal.ofReal_le_ofReal hc_ge_c0
  have hD_neg : discrimPoly p c < 0 := discrimPoly_neg_of_lt_evenOptCR hp1 hc_lo hc_lt
  set B := normalizeSide A
  obtain ⟨_, hinv⟩ := period_invariants hpos A hc_nn hcr
  have hfp := periodFinish_props hpos A hc_nn hcr
  have hgrowth := (min_x_growth hpos A hc_nn hcr).2
  set r := periodRadius B
  set t := periodTime B
  set T := periodFinishTime B
  set b := periodFinishRadius B
  have hT_cr2 : ∀ i, T i ≤ c * b i := fun i ↦ (hfp i).2.2.2.2.2.2.1
  have ht_cr1 : ∀ i, t i ≤ c * r i := fun i ↦ (hinv i).2.2.2.2.2.2.2.2
  have hT_low : ∀ i, (p : ℝ) * (r (i + 2) + r (i + 1) - 2) + b i +
      2 * ∑ j ∈ Finset.range i, b j ≤ T i :=
    fun i ↦ periodFinishTime_ge_crossing_bound hp hpos A hc_nn hcr i
  have ht_low : ∀ i, (p : ℝ) * (r (i + 2) + r (i + 1) - 2) + r (i + 1) +
      2 * ∑ j ∈ Finset.range (i + 1), b j ≤ t (i + 1) := by
    intro i
    rw [Finset.sum_range_succ]
    linarith [hT_low i, (hfp i).2.2.2.2.2.2.2]
  -- Telescoping recurrence for `∑_{j ≤ i} b j` with weight `w = (c + 1) / (c - 1) > 1`.
  set w : ℝ := (c + 1) / (c - 1)
  have hcm1 : 0 < c - 1 := by linarith
  have hw_gt1 : 1 < w := by
    dsimp only [w]; rw [one_lt_div hcm1]; linarith
  have hw_mul : w * (c - 1) = c + 1 := by dsimp only [w]; field_simp [hcm1.ne']
  have hS_step : ∀ i : ℕ,
      (c + 1) * ∑ j ∈ Finset.range i, b j + (p : ℝ) * (r (i + 2) + r (i + 1) - 2) ≤
        (c - 1) * ∑ j ∈ Finset.range (i + 1), b j := by
    intro i
    rw [Finset.sum_range_succ]
    linarith [hT_low i, hT_cr2 i]
  have hS_w : ∀ i : ℕ,
      ∑ j ∈ Finset.range (i + 1), w ^ (i - j) * ((p : ℝ) * (r (j + 2) + r (j + 1) - 2)) ≤
        (c - 1) * ∑ j ∈ Finset.range (i + 1), b j := by
    intro i
    induction i with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero, one_mul]
      have h0 := hS_step 0
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add,
        Finset.range_one, Finset.sum_singleton] at h0
      exact h0
    | succ i ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, one_mul]
      have hshift :
          ∑ j ∈ Finset.range (i + 1), w ^ (i + 1 - j) * ((p : ℝ) * (r (j + 2) + r (j + 1) - 2)) =
            w * ∑ j ∈ Finset.range (i + 1),
              w ^ (i - j) * ((p : ℝ) * (r (j + 2) + r (j + 1) - 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hsub : i + 1 - j = (i - j) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      rw [hshift]
      have h1 : w * ∑ j ∈ Finset.range (i + 1),
            w ^ (i - j) * ((p : ℝ) * (r (j + 2) + r (j + 1) - 2)) ≤
          w * ((c - 1) * ∑ j ∈ Finset.range (i + 1), b j) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have h2 : w * ((c - 1) * ∑ j ∈ Finset.range (i + 1), b j) =
          (c + 1) * ∑ j ∈ Finset.range (i + 1), b j := by
        rw [← mul_assoc, hw_mul]
      linarith [hS_step (i + 1)]
  -- Pick `k` large enough via `min_x_growth` so `r (k + 2) / w^k ≥ 2 * c`.
  have hexists_k : ∃ k : ℕ, 2 * c ≤ r (k + 2) / w ^ k := by
    set q : ℝ := c / (w * (c - 2))
    have hcm2 : 0 < c - 2 := by linarith
    have hq_gt1 : 1 < q := by
      dsimp only [q, w]
      have hden : 0 < (c + 1) / (c - 1) * (c - 2) := by positivity
      rw [one_lt_div hden]
      have hEq : (c + 1) / (c - 1) * (c - 2) = (c ^ 2 - c - 2) / (c - 1) := by
        field_simp [hcm1.ne']; ring
      rw [hEq, div_lt_iff₀ hcm1]
      nlinarith
    obtain ⟨k, hk⟩ := exists_nat_gt (c ^ 2 / (q - 1))
    refine ⟨k, ?_⟩
    have hbern := bernoulli_pow_ge hq_gt1.le k
    have hqk : c ^ 2 ≤ q ^ k := by
      have h1 : c ^ 2 < (k : ℝ) * (q - 1) := (div_lt_iff₀ (by linarith)).mp hk
      linarith
    have hg := hgrowth k
    have hq_pow : (2 / c) * q ^ k = ((2 / c) * (c / (c - 2)) ^ k) / w ^ k := by
      dsimp only [q]
      have hw0 : w ≠ 0 := by linarith
      have hcm2' : c - 2 ≠ 0 := hcm2.ne'
      rw [div_pow, mul_pow, div_pow]
      field_simp [hw0, hcm2', (show c ≠ 0 by linarith)]
      rw [← mul_pow, mul_div_cancel₀ _ hcm2']
    have h2c : 2 * c ≤ (2 / c) * q ^ k := by
      have hc0 : 0 < c := by linarith
      have hEq : 2 * c = (2 / c) * c ^ 2 := by field_simp [hc0.ne']
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hqk (by positivity)
    have hdiv : ((2 / c) * (c / (c - 2)) ^ k) / w ^ k ≤ r (k + 2) / w ^ k :=
      div_le_div_of_nonneg_right hg (pow_nonneg (by linarith) k)
    linarith
  obtain ⟨k, hk_large⟩ := hexists_k
  -- Define `z i = ∑ j ∈ Ico (k + 1) (i + 1), w^(i - j) * r (j + 2)` (`main.tex:754`).
  let z : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.Ico (k + 1) (i + 1), w ^ (i - j) * r (j + 2)
  have hz_pos : ∀ i, k + 1 ≤ i → 0 < z i := by
    intro i hi
    dsimp only [z]
    have hmem : k + 1 ∈ Finset.Ico (k + 1) (i + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hterm : 0 < w ^ (i - (k + 1)) * r (k + 3) :=
      mul_pos (pow_pos (by linarith) _) (by linarith [(hinv (k + 3)).2.1])
    have hle := Finset.single_le_sum (f := fun j ↦ w ^ (i - j) * r (j + 2))
      (fun j _ ↦ mul_nonneg (pow_nonneg (by linarith) _) (by linarith [(hinv (j + 2)).2.1])) hmem
    linarith
  have hz_rec : ∀ i, k + 1 ≤ i → r (i + 2) = z i - w * z (i - 1) := by
    intro i hi
    dsimp only [z]
    have hsub_i : i - 1 + 1 = i := by omega
    rw [hsub_i, Finset.sum_Ico_succ_top hi, Nat.sub_self, pow_zero, one_mul]
    have hshift :
        ∑ j ∈ Finset.Ico (k + 1) i, w ^ (i - j) * r (j + 2) =
          w * ∑ j ∈ Finset.Ico (k + 1) i, w ^ (i - 1 - j) * r (j + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hs : i - j = (i - 1 - j) + 1 := by omega
      rw [hs, pow_succ']
      ring
    linarith
  -- Show `(c - 1) * ∑_{j ≤ i} b j ≥ p * (z i + z (i - 1)) + p * (c - 1)` for all `i ≥ k + 1`.
  have hsum_b_ge : ∀ i, k + 1 ≤ i →
      (p : ℝ) * (z i + z (i - 1)) + (p : ℝ) * (c - 1) ≤
        (c - 1) * ∑ j ∈ Finset.range (i + 1), b j := by
    intro i hi
    have h1 := hS_w i
    -- Split the LHS of `hS_w i` into `r (j + 2)` sum, `r (j + 1)` sum, and `-2` geometric sum.
    have hsplit_all :
        ∑ j ∈ Finset.range (i + 1), w ^ (i - j) * ((p : ℝ) * (r (j + 2) + r (j + 1) - 2)) =
          (p : ℝ) * (∑ j ∈ Finset.range (i + 1), w ^ (i - j) * r (j + 2) +
            ∑ j ∈ Finset.range (i + 1), w ^ (i - j) * r (j + 1) -
            2 * ∑ j ∈ Finset.range (i + 1), w ^ (i - j)) := by
      rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, ← mul_assoc, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    -- First sum: `∑_{j ≤ i} w^(i-j) r (j+2) = z i + ∑_{j ≤ k} w^(i-j) r (j+2)`.
    have hS1 :
        ∑ j ∈ Finset.range (i + 1), w ^ (i - j) * r (j + 2) =
          z i + ∑ j ∈ Finset.range (k + 1), w ^ (i - j) * r (j + 2) := by
      dsimp only [z]
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      have hcon := Finset.sum_Ico_consecutive (fun j ↦ w ^ (i - j) * r (j + 2))
        (Nat.zero_le (k + 1)) (by omega : k + 1 ≤ i + 1)
      linarith
    -- Second sum: `∑_{j ≤ i} w^(i-j) r (j+1) = w^i + z (i-1) + ∑_{j ≤ k} w^(i-1-j) r (j+2)`.
    have hS2 :
        ∑ j ∈ Finset.range (i + 1), w ^ (i - j) * r (j + 1) =
          w ^ i + z (i - 1) + ∑ j ∈ Finset.range (k + 1), w ^ (i - 1 - j) * r (j + 2) := by
      have hr1 : r 1 = 1 := periodRadius_one B
      rw [Finset.sum_range_succ', Nat.sub_zero, zero_add, hr1, mul_one]
      have hshift :
          ∑ j ∈ Finset.range i, w ^ (i - (j + 1)) * r (j + 1 + 1) =
            ∑ j ∈ Finset.range i, w ^ (i - 1 - j) * r (j + 2) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hs : i - (j + 1) = i - 1 - j := by omega
          rw [hs]
      rw [hshift]
      dsimp only [z]
      have hsub : i - 1 + 1 = i := by omega
      rw [hsub, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      have hcon := Finset.sum_Ico_consecutive (fun j ↦ w ^ (i - 1 - j) * r (j + 2))
        (Nat.zero_le (k + 1)) hi
      linarith
    -- Geometric sum bound: `2 * ∑_{j ≤ i} w^(i-j) ≤ (c + 1) * w^i`.
    have hgeom : 2 * ∑ j ∈ Finset.range (i + 1), w ^ (i - j) ≤ (c + 1) * w ^ i := by
      have hrev : ∑ j ∈ Finset.range (i + 1), w ^ (i - j) = ∑ j ∈ Finset.range (i + 1), w ^ j := by
        simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun j ↦ w ^ j) (i + 1)
      have hwm1 : 0 < w - 1 := by linarith
      have hsum_w_all : ∀ n : ℕ, (w - 1) * ∑ j ∈ Finset.range (n + 1), w ^ j = w ^ (n + 1) - 1 := by
        intro n
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]
          ring
      have hsum_w := hsum_w_all i
      have hwm1_eq : w - 1 = 2 / (c - 1) := by dsimp only [w]; field_simp [hcm1.ne']; ring
      have hfrac : ∑ j ∈ Finset.range (i + 1), w ^ j ≤ (w / (w - 1)) * w ^ i := by
        rw [← mul_le_mul_iff_right₀ hwm1]
        have hR : (w - 1) * ((w / (w - 1)) * w ^ i) = w ^ (i + 1) := by
          rw [pow_succ']; field_simp [hwm1.ne']
        linarith
      have hcoef : 2 * (w / (w - 1)) = c + 1 := by
        dsimp only [w]; field_simp [hcm1.ne', hwm1.ne']; ring
      calc
        2 * ∑ j ∈ Finset.range (i + 1), w ^ (i - j)
            = 2 * ∑ j ∈ Finset.range (i + 1), w ^ j := by rw [hrev]
        _ ≤ 2 * ((w / (w - 1)) * w ^ i) := by linarith
        _ = (2 * (w / (w - 1))) * w ^ i := by ring
        _ = (c + 1) * w ^ i := by rw [hcoef]
    -- Early-term lower bound: `∑_{j ≤ k} w^(i-j) r (j+2) ≥ 2 * c * w^i`.
    have hearly1 : 2 * c * w ^ i ≤ ∑ j ∈ Finset.range (k + 1), w ^ (i - j) * r (j + 2) := by
      have hsingle : w ^ (i - k) * r (k + 2) ≤
          ∑ j ∈ Finset.range (k + 1), w ^ (i - j) * r (j + 2) :=
        Finset.single_le_sum (f := fun j ↦ w ^ (i - j) * r (j + 2))
          (fun j _ ↦ mul_nonneg (pow_nonneg (by linarith) _) (by linarith [(hinv (j + 2)).2.1]))
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have hpow_eq : w ^ (i - k) * r (k + 2) = w ^ i * (r (k + 2) / w ^ k) := by
        have hw0 : w ≠ 0 := by linarith
        have hmul_pow : w ^ (i - k) * w ^ k = w ^ i := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        field_simp [hw0]
        rw [← hmul_pow]
        ring
      have h1' : 2 * c * w ^ i ≤ w ^ i * (r (k + 2) / w ^ k) := by
        have hw_nn : 0 ≤ w ^ i := pow_nonneg (by linarith) i
        nlinarith
      linarith
    have hearly2 : 0 ≤ ∑ j ∈ Finset.range (k + 1), w ^ (i - 1 - j) * r (j + 2) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (pow_nonneg (by linarith) _) (by linarith [(hinv (j + 2)).2.1])
    have hwi_ge1 : 1 ≤ w ^ i := one_le_pow₀ hw_gt1.le
    have hinner :
        z i + z (i - 1) + (c - 1) ≤
          ∑ j ∈ Finset.range (i + 1), w ^ (i - j) * r (j + 2) +
            ∑ j ∈ Finset.range (i + 1), w ^ (i - j) * r (j + 1) -
            2 * ∑ j ∈ Finset.range (i + 1), w ^ (i - j) := by
      rw [hS1, hS2]
      nlinarith
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [hsplit_all] at h1
    nlinarith
  -- Invoke `general_becknewman` on `y m := z (m + k + 1)`.
  set a_bn : ℝ := (c - 1) ^ 2 / ((p : ℝ) * (c + 1))
  set b_bn : ℝ := (c - 1 - (p : ℝ)) / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have ha_pos : 0 < a_bn := by dsimp only [a_bn]; positivity
  have hb_pos : 0 < b_bn := by dsimp only [b_bn]; exact div_pos (by linarith) hp_pos
  have hdisc_neg : a_bn ^ 2 - 4 * b_bn < 0 := by
    dsimp only [a_bn, b_bn]
    have hEq := discrimPoly_div_sq hpos (show c + 1 ≠ 0 by linarith)
    rw [hEq]
    exact div_neg_of_neg_of_pos hD_neg (by positivity)
  let y : ℕ → ℝ := fun m ↦ z (m + k + 1)
  have hy_pos : ∀ m : ℕ, 0 < y m := fun m ↦ hz_pos (m + k + 1) (by omega)
  have hy_rec : ∀ m : ℕ, y (m + 2) ≤ a_bn * y (m + 1) - b_bn * y m := by
    intro m
    set n : ℕ := m + k + 4
    have hn_ge : k + 1 ≤ n := by omega
    have hn1_ge : k + 1 ≤ n - 1 := by omega
    have hbn := hsum_b_ge (n - 1) hn1_ge
    have htn := ht_low (n - 1)
    have hcr_n := ht_cr1 n
    have hsub1 : n - 1 + 1 = n := by omega
    have hsub2 : n - 1 + 2 = n + 1 := by omega
    rw [hsub1] at hbn
    rw [hsub1, hsub2] at htn
    have hcomb :
        (p : ℝ) * (r (n + 1) + r n - 2) + r n + 2 * ∑ j ∈ Finset.range n, b j ≤ c * r n := by
      linarith
    have hmul_c :
        (c - 1) * ((p : ℝ) * (r (n + 1) + r n) - (c - 1) * r n) +
          2 * ((p : ℝ) * (z (n - 1) + z (n - 2))) ≤ 0 := by
      have h1' : (c - 1) * ((p : ℝ) * (r (n + 1) + r n - 2) + 2 * ∑ j ∈ Finset.range n, b j) ≤
          (c - 1) * ((c - 1) * r n) :=
        mul_le_mul_of_nonneg_left (by linarith) hcm1.le
      have hsub_z : n - 1 - 1 = n - 2 := by omega
      rw [hsub_z] at hbn
      linarith
    have hr1_eq : r (n + 1) = z (n - 1) - w * z (n - 2) := by
      have h := hz_rec (n - 1) (by omega)
      have h1' : n - 1 + 2 = n + 1 := by omega
      have h2' : n - 1 - 1 = n - 2 := by omega
      rwa [h1', h2'] at h
    have hr0_eq : r n = z (n - 2) - w * z (n - 3) := by
      have h := hz_rec (n - 2) (by omega)
      have h1' : n - 2 + 2 = n := by omega
      have h2' : n - 2 - 1 = n - 3 := by omega
      rwa [h1', h2'] at h
    rw [hr1_eq, hr0_eq] at hmul_c
    have hlin :
        (p : ℝ) * (c + 1) * z (n - 1) - (c - 1) ^ 2 * z (n - 2) +
          (c + 1) * (c - 1 - (p : ℝ)) * z (n - 3) ≤ 0 := by
      have hEq :
          (c - 1) * ((p : ℝ) * ((z (n - 1) - w * z (n - 2)) + (z (n - 2) - w * z (n - 3))) -
              (c - 1) * (z (n - 2) - w * z (n - 3))) +
            2 * ((p : ℝ) * (z (n - 1) + z (n - 2))) =
          (p : ℝ) * (c + 1) * z (n - 1) - (c - 1) ^ 2 * z (n - 2) +
            (c + 1) * (c - 1 - (p : ℝ)) * z (n - 3) := by
        linear_combination ((c - 1 - (p : ℝ)) * z (n - 3) - (p : ℝ) * z (n - 2)) * hw_mul
      linarith
    have hy0 : z (n - 3) = y m := rfl
    have hy1 : z (n - 2) = y (m + 1) := by dsimp only [y, n]; congr 1; omega
    have hy2 : z (n - 1) = y (m + 2) := by dsimp only [y, n]; congr 1; omega
    rw [hy0, hy1, hy2] at hlin
    have hpc_pos : 0 < (p : ℝ) * (c + 1) := by positivity
    have hmul_div : (p : ℝ) * (c + 1) * y (m + 2) ≤
        (p : ℝ) * (c + 1) * (a_bn * y (m + 1) - b_bn * y m) := by
      have hR : (p : ℝ) * (c + 1) * (a_bn * y (m + 1) - b_bn * y m) =
          (c - 1) ^ 2 * y (m + 1) - (c + 1) * (c - 1 - (p : ℝ)) * y m := by
        dsimp only [a_bn, b_bn]
        field_simp [hp_pos.ne', (show c + 1 ≠ 0 by linarith)]
      linarith
    exact le_of_mul_le_mul_left hmul_div hpc_pos
  exact general_becknewman ha_pos hb_pos hdisc_neg y hy_pos hy_rec

end Papers.arxiv_2502_07000
