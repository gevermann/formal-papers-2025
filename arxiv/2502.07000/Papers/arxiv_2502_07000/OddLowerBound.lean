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

public import Papers.arxiv_2502_07000.Crossing
public import Papers.arxiv_2502_07000.Discriminant
public import Papers.arxiv_2502_07000.PeriodExtraction
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Period Growth and Matching Odd-Mode Lower Bound

Proofs of Lemma 3 (`lem:min_x_growth`, `min_x_growth`) and Theorem 3 (`thm:odd_lowbound`,
`odd_lowbound`) from Section 3 of Coleman–Ivanov–Kranakis–Krizanc–Morales Ponce
(`arXiv:2502.07000`), together with shared crossing-packing and summation helpers reused in the
even-mode lower bound.

## Main results

- `min_x_growth` (Lemma 3, `lem:min_x_growth`): any algorithm with competitive ratio at most `c`
  satisfies `2 < c` and `|x_i| ≥ (2 / c) * (c / (c - 2))^i` for all `i`.
- `odd_lowbound` (Theorem 3, `thm:odd_lowbound`): for odd `p`, every `SearchAlgorithm p` has
  `ENNReal.ofReal (oddOptCR p) ≤ competitiveRatio A`.
-/

public section

namespace Papers.arxiv_2502_07000

open scoped ENNReal

/-! ### Crossing-Count and Summation Helpers -/

/-- Two-sided interval packing helper for `sum_weighted_intervals_le_totalDuration`: combines
ordered disjoint intervals `[loN k, hiN k]` on the negative half-line (`[-hiN k, -loN k]`) with
ordered disjoint intervals `[loP k, hiP k]` on the positive half-line. -/
lemma sum_pos_and_neg_intervals_le_totalDuration {p : ℕ} (L : List (Segment p))
    (F : Finset ℝ) (hsub : segEndpoints L ⊆ F) (nN nP : ℕ)
    (loN hiN loP hiP : ℕ → ℝ) (wN wP : ℕ → ℕ)
    (hN0 : ∀ k < nN, 0 ≤ loN k ∧ loN k ≤ hiN k)
    (hNord : ∀ k, k + 1 < nN → hiN k ≤ loN (k + 1))
    (hP0 : ∀ k < nP, 0 ≤ loP k ∧ loP k ≤ hiP k)
    (hPord : ∀ k, k + 1 < nP → hiP k ≤ loP (k + 1))
    (hNcross : ∀ k < nN, ∀ x, -hiN k < x → x < -loN k → x ∉ F → wN k ≤ crossingCount L x)
    (hPcross : ∀ k < nP, ∀ x, loP k < x → x < hiP k → x ∉ F → wP k ≤ crossingCount L x) :
    ∑ k ∈ Finset.range nN, (wN k : ℝ) * (hiN k - loN k) +
      ∑ k ∈ Finset.range nP, (wP k : ℝ) * (hiP k - loP k) ≤ totalDuration L := by
  let a : ℕ → ℝ := fun k ↦ if k < nN then -hiN (nN - 1 - k) else loP (k - nN)
  let b : ℕ → ℝ := fun k ↦ if k < nN then -loN (nN - 1 - k) else hiP (k - nN)
  let w : ℕ → ℕ := fun k ↦ if k < nN then wN (nN - 1 - k) else wP (k - nN)
  have hab : ∀ k < nN + nP, a k ≤ b k := by
    intro k hk
    dsimp only [a, b]
    split_ifs with hlt
    · linarith [(hN0 (nN - 1 - k) (by omega)).2]
    · exact (hP0 (k - nN) (by omega)).2
  have hord : ∀ k, k + 1 < nN + nP → b k ≤ a (k + 1) := by
    intro k hk
    dsimp only [a, b]
    by_cases h1 : k + 1 < nN
    · have h0 : k < nN := by omega
      simp only [h0, h1, ↓reduceIte]
      have hstep := hNord (nN - 1 - (k + 1)) (by omega)
      have heq : nN - 1 - (k + 1) + 1 = nN - 1 - k := by omega
      rw [heq] at hstep
      linarith
    · by_cases h0 : k < nN
      · simp only [h0, h1, ↓reduceIte]
        have hloN : 0 ≤ loN (nN - 1 - k) := (hN0 (nN - 1 - k) (by omega)).1
        have hloP : 0 ≤ loP (k + 1 - nN) := (hP0 (k + 1 - nN) (by omega)).1
        linarith
      · simp only [h0, h1, ↓reduceIte]
        have hstep := hPord (k - nN) (by omega)
        have heq : k - nN + 1 = k + 1 - nN := by omega
        rwa [heq] at hstep
  have hbound : ∀ k < nN + nP, ∀ x, a k < x → x < b k → x ∉ F → w k ≤ crossingCount L x := by
    intro k hk x hx1 hx2 hxF
    dsimp only [a, b, w] at hx1 hx2 ⊢
    split_ifs at hx1 hx2 ⊢ with hlt
    · exact hNcross (nN - 1 - k) (by omega) x hx1 hx2 hxF
    · exact hPcross (k - nN) (by omega) x hx1 hx2 hxF
  have hmain := sum_weighted_intervals_le_totalDuration L F hsub (nN + nP) a b w hab hord hbound
  rw [Finset.sum_range_add] at hmain
  have hneg : ∑ k ∈ Finset.range nN, (w k : ℝ) * (b k - a k) =
      ∑ k ∈ Finset.range nN, (wN k : ℝ) * (hiN k - loN k) := by
    have hcongr : ∀ k ∈ Finset.range nN,
        (w k : ℝ) * (b k - a k) =
          (wN (nN - 1 - k) : ℝ) * (hiN (nN - 1 - k) - loN (nN - 1 - k)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      dsimp only [a, b, w]
      simp only [hk, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hcongr]
    exact Finset.sum_range_reflect (fun j ↦ (wN j : ℝ) * (hiN j - loN j)) nN
  have hpos : ∑ k ∈ Finset.range nP, (w (nN + k) : ℝ) * (b (nN + k) - a (nN + k)) =
      ∑ k ∈ Finset.range nP, (wP k : ℝ) * (hiP k - loP k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [a, b, w]
    have hnot : ¬ (nN + k < nN) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
  linarith

/-- Parity split of `∑ j < m + 1, f j` into even and odd indices. -/
lemma sum_even_add_sum_odd (f : ℕ → ℝ) (m : ℕ) :
    ∑ s ∈ Finset.range (m / 2 + 1), f (2 * s) +
      ∑ s ∈ Finset.range ((m + 1) / 2), f (2 * s + 1) =
      ∑ j ∈ Finset.range (m + 1), f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (f := f) (m + 1)]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 : (m + 1) / 2 + 1 = m / 2 + 1 := by omega
      have h2 : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      have h3 : 2 * ((m + 1) / 2) + 1 = m + 1 := by omega
      rw [h1, h2, Finset.sum_range_succ (f := fun s ↦ f (2 * s + 1)) ((m + 1) / 2), h3]
      linarith
    · have h1 : (m + 1) / 2 + 1 = (m / 2 + 1) + 1 := by omega
      have h2 : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
      have h3 : 2 * (m / 2 + 1) = m + 1 := by omega
      rw [h1, h2, Finset.sum_range_succ (f := fun s ↦ f (2 * s)) (m / 2 + 1), h3]
      linarith

/-- Split `∑ k < 2 * N + 1, g k` into `g 0` plus paired adjacent terms. -/
lemma sum_range_two_mul_add_one (g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N + 1), g k =
      g 0 + ∑ s ∈ Finset.range N, (g (2 * s + 1) + g (2 * s + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Any slice `D.slice a b` whose endpoints straddle `x ∉ segEndpoints` crosses `x` at least
once. -/
lemma one_le_crossingCount_slice_of_between {p : ℕ} (D : DiscreteSearch p) {a b x : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (h1 : min (D.pos a) (D.pos b) < x) (h2 : x < max (D.pos a) (D.pos b))
    (hout : x ∉ segEndpoints (D.slice a b ha hab)) :
    1 ≤ crossingCount (D.slice a b ha hab) x := by
  have hodd : Odd (crossingCount (D.slice a b ha hab) x) :=
    (odd_crossingCount_iff (D.isChain_slice ha hab) hout).mpr ⟨h1, h2⟩
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Parity bump: if `L` is a chain from `0` to `endPos` whose endpoints do not straddle `x`,
`p ≤ crossingCount L x`, and `Even q` with `q ≤ p + 1`, then `q ≤ crossingCount L x`. -/
private lemma even_le_crossingCount_of_not_between {p q : ℕ} {L : List (Segment p)} {endPos x : ℝ}
    (hchain : IsChain L 0 endPos) (hout : x ∉ segEndpoints L)
    (hnot : ¬ (min 0 endPos < x ∧ x < max 0 endPos))
    (hp_le : p ≤ crossingCount L x) (hq_even : Even q) (hq_le : q ≤ p + 1) :
    q ≤ crossingCount L x := by
  have hnot_odd : ¬ Odd (crossingCount L x) := by
    rw [odd_crossingCount_iff hchain hout]
    exact hnot
  have heven : Even (crossingCount L x) := Nat.not_odd_iff_even.mp hnot_odd
  obtain ⟨a, ha⟩ := hq_even
  obtain ⟨b, hb⟩ := heven
  omega

/-- Monotonicity of `periodRadius B` along indices of the same parity (`r_j ≤ r_k` when `j ≤ k`
and `j % 2 = k % 2`). -/
lemma periodRadius_le_of_same_parity {p : ℕ} {B : SearchAlgorithm p}
    (hstep : ∀ i, periodRadius B i < periodRadius B (i + 2)) {j k : ℕ}
    (hjk : j ≤ k) (hpar : j % 2 = k % 2) :
    periodRadius B j ≤ periodRadius B k := by
  have hd : ∃ d : ℕ, k = j + 2 * d := ⟨(k - j) / 2, by omega⟩
  obtain ⟨d, rfl⟩ := hd
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := (hstep (j + 2 * d)).le
    rw [show j + 2 * (d + 1) = j + 2 * d + 2 by omega]
    exact le_trans h1 h2

/-- Telescoping sum helper: `∑_{j < n} (r (j + 2) - r j) = r (n + 1) + r n - 2` when
`r 0 = 1` and `r 1 = 1`. -/
lemma sum_radii_diff (r : ℕ → ℝ) (hr0 : r 0 = 1) (hr1 : r 1 = 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, (r (j + 2) - r j) = r (n + 1) + r n - 2 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, hr0, hr1]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-! ### Unified Crossing-Count Lower Bound (for Lemma 3 and Theorem 3) -/

/-- Unified crossing-count lower bound on `t_{m+1}`: for any even `q ≤ p + 1` and any `m : ℕ`,
`(2m + 3) + ∑_{j=0}^m (q + m - j) (r_{j+2} - r_j) ≤ t_{m+1}`. -/
private lemma periodTime_ge_crossing_bound {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p)
    {c : ℝ} (hc : 0 ≤ c) (hcr : competitiveRatio A ≤ ENNReal.ofReal c)
    {q : ℕ} (hq_even : Even q) (hq_le : q ≤ p + 1) (m : ℕ) :
    let B := normalizeSide A
    (2 * (m : ℝ) + 3) +
      ∑ j ∈ Finset.range (m + 1),
        ((q + m - j : ℕ) : ℝ) * (periodRadius B (j + 2) - periodRadius B j) ≤
      periodTime B (m + 1) := by
  set B := normalizeSide A
  obtain ⟨hcrB_eq, hinv⟩ := period_invariants hp A hc hcr
  set r := periodRadius B
  set t := periodTime B
  have hr_step : ∀ i, r i < r (i + 2) := fun i ↦ (hinv i).2.2.1
  have hr_ge1 : ∀ i, 1 ≤ r i := fun i ↦ (hinv i).2.1
  have ht_ge1 : ∀ i, 1 ≤ t i := fun i ↦ (hinv i).1
  have ht_gap : ∀ i, t i + r i + r (i + 1) ≤ t (i + 1) := fun i ↦ (hinv i).2.2.2.1
  have hpos : ∀ i, B.pos (t i) = (-1 : ℝ) ^ i * r i := fun i ↦ (hinv i).2.2.2.2.1
  have ht_mono : Monotone t := monotone_nat_of_le_succ fun i ↦ by
    linarith [ht_gap i, hr_ge1 i, hr_ge1 (i + 1)]
  -- Prove the inequality up to `O(ε)` for every small `ε ∈ (0, 1/4)`, then let `ε → 0`.
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      (2 * (m : ℝ) + 3) +
        ∑ j ∈ Finset.range (m + 1), ((q + m - j : ℕ) : ℝ) * (r (j + 2) - r j) -
          (4 * ((q + m + 2 : ℕ) : ℝ) * ((m : ℝ) + 3) + 1) * ε ≤ t (m + 1) := by
    intro ε hε hε4
    set T : ℝ := t (m + 1) + 1
    have hT : 0 < T := by dsimp only [T]; linarith [ht_ge1 (m + 1)]
    obtain ⟨D, hDpos, hDup, _⟩ := B.approximable T ε hT hε
    let τ : ℕ → ℝ := fun k ↦ match k with
      | 0 => 0
      | k + 1 => t k + ε
    have hτ0 : τ 0 = 0 := rfl
    have hτ_mono : ∀ k, τ k ≤ τ (k + 1) := by
      intro k
      cases k with
      | zero => dsimp only [τ]; linarith [ht_ge1 0]
      | succ k =>
        dsimp only [τ]
        linarith [ht_gap k, hr_ge1 k, hr_ge1 (k + 1)]
    set L := D.multiSlice τ hτ0.ge hτ_mono (m + 2)
    set F := segEndpoints L
    have hL_dur : totalDuration L = t (m + 1) + ε := by
      dsimp only [L]
      rw [D.totalDuration_multiSlice τ hτ0.ge hτ_mono (m + 2), hτ0, sub_zero]
    -- Position error at every milestone `k ≤ m + 1`: `|D.pos (τ (k + 1)) - (-1)^k r k| ≤ 2ε`.
    have hpos_err : ∀ k ≤ m + 1, |D.pos (τ (k + 1)) - (-1 : ℝ) ^ k * r k| ≤ 2 * ε := by
      intro k hk
      have htk_le : t k ≤ T := by
        dsimp only [T]; linarith [ht_mono hk]
      have h1 : |D.pos (t k) - B.pos (t k)| ≤ ε := hDpos (t k) (by linarith [ht_ge1 k]) htk_le
      have h2 : |D.pos (t k + ε) - D.pos (t k)| ≤ ε := by
        have hlip := D.lipschitz_pos (t₁ := t k + ε) (t₂ := t k)
          (by linarith [ht_ge1 k]) (by linarith [ht_ge1 k])
        rw [add_sub_cancel_left, abs_of_pos hε] at hlip
        exact hlip
      rw [hpos k] at h1
      dsimp only [τ]
      have htri : |D.pos (t k + ε) - (-1 : ℝ) ^ k * r k| ≤
          |D.pos (t k + ε) - D.pos (t k)| + |D.pos (t k) - (-1 : ℝ) ^ k * r k| := by
        have hEq : D.pos (t k + ε) - (-1 : ℝ) ^ k * r k =
            (D.pos (t k + ε) - D.pos (t k)) + (D.pos (t k) - (-1 : ℝ) ^ k * r k) := by ring
        rw [hEq]
        exact abs_add_le _ _
      linarith
    -- Signed endpoint bounds at milestones `k ≤ m + 1`.
    have hpos_even : ∀ k ≤ m + 1, Even k → r k - 2 * ε ≤ D.pos (τ (k + 1)) := by
      intro k hk ⟨s, hs⟩
      have he := hpos_err k hk
      have hp1 : (-1 : ℝ) ^ k = 1 := by subst hs; simp [← two_mul, pow_mul]
      rw [hp1, one_mul, abs_le] at he
      linarith
    have hpos_odd : ∀ k ≤ m + 1, Odd k → D.pos (τ (k + 1)) ≤ -(r k - 2 * ε) := by
      intro k hk ⟨s, hs⟩
      have he := hpos_err k hk
      have hp1 : (-1 : ℝ) ^ k = -1 := by subst hs; simp [pow_succ, pow_mul]
      rw [hp1, neg_one_mul, abs_le] at he
      linarith
    have hpos0 : D.pos (τ 0) = 0 := by rw [hτ0, D.pos_zero]
    -- Helper: any slice `k ∈ [1, m + 1]` crosses every `x ∈ (-1 + 2ε, 1 - 2ε)`.
    have hinner_slice : ∀ k, 1 ≤ k → k ≤ m + 1 → ∀ x, -(1 - 2 * ε) < x → x < 1 - 2 * ε →
        x ∉ F →
        1 ≤ crossingCount (D.slice (τ k) (τ (k + 1))
          (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le k))) (hτ_mono k)) x := by
      intro k hk1 hkm x hx1 hx2 hxF
      have hout : x ∉ segEndpoints (D.slice (τ k) (τ (k + 1))
          (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le k))) (hτ_mono k)) :=
        fun hmem ↦ hxF (D.segEndpoints_slice_subset_multiSlice τ hτ0.ge hτ_mono (by omega) hmem)
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      apply one_le_crossingCount_slice_of_between D _ (hτ_mono (k' + 1)) _ _ hout
      · rcases Nat.even_or_odd k' with hev | hodd
        · have hodd' : Odd (k' + 1) := by obtain ⟨s, hs⟩ := hev; exact ⟨s, by omega⟩
          have hb := hpos_odd (k' + 1) (by omega) hodd'
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hr_ge1 (k' + 1)])
        · have ha := hpos_odd k' (by omega) hodd
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hr_ge1 k'])
      · rcases Nat.even_or_odd k' with hev | hodd
        · have ha := hpos_even k' (by omega) hev
          exact lt_of_lt_of_le (by linarith [hr_ge1 k']) (le_max_left _ _)
        · have hev' : Even (k' + 1) := by obtain ⟨s, hs⟩ := hodd; exact ⟨s + 1, by omega⟩
          have hb := hpos_even (k' + 1) (by omega) hev'
          exact lt_of_lt_of_le (by linarith [hr_ge1 (k' + 1)]) (le_max_right _ _)
    -- Helper: outer crossing bound on `(-1)^j * u` for `j ≤ m` and `u ∈ (r j + 2ε, r (j+2) - 2ε)`.
    have houter_cross : ∀ j ≤ m, ∀ u : ℝ, r j + 2 * ε < u → u < r (j + 2) - 2 * ε →
        ((-1 : ℝ) ^ j * u) ∉ F →
        q + m - j ≤ crossingCount L ((-1 : ℝ) ^ j * u) := by
      intro j hj u hu1 hu2 hxF
      set x : ℝ := (-1 : ℝ) ^ j * u
      have hu_ge1 : 1 < u := by linarith [hr_ge1 j]
      have habs_x : |x| = u := by
        dsimp only [x]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by linarith)]
      -- Split `L` at milestone `j + 2`: `L = prefix (j + 2) ++ suffix [j + 2, m + 2)`.
      have hdecomp := D.crossingCount_multiSlice_ge_prefix_add_sum τ hτ0.ge hτ_mono
        (show j + 2 ≤ m + 2 by omega) x
      have hout_pref : x ∉ segEndpoints (D.multiSlice τ hτ0.ge hτ_mono (j + 2)) := fun hmem ↦
        hxF (D.segEndpoints_multiSlice_mono τ hτ0.ge hτ_mono (by omega) hmem)
      -- 1) Prefix `j + 2` has at least `q` crossings (by exploration + opposite-side parity).
      have hBexp : B.explored x (t (j + 1)) := by
        have hR : centralIslandRadius B j (t (j + 1)) = r (j + 2) := (periodRadius_add_two B j).symm
        exact explored_of_lt_centralIslandRadius hp B j (by linarith [ht_ge1 (j + 1)])
          (by linarith) (by linarith)
      have hDexp : D.explored x (τ (j + 2)) := by
        dsimp only [τ]
        exact hDup (t (j + 1)) x (by linarith [ht_ge1 (j + 1)])
          (by dsimp only [T]; linarith [ht_mono (show j + 1 ≤ m + 1 by omega)]) hBexp
      have hp_le : p ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (j + 2)) x :=
        D.p_le_crossingCount_multiSlice_of_explored τ hτ0 hτ_mono (j + 2)
          (by rw [habs_x]; linarith) hDexp hout_pref
      have hchain_pref : IsChain (D.multiSlice τ hτ0.ge hτ_mono (j + 2)) 0 (D.pos (τ (j + 2))) := by
        have hc' := D.isChain_multiSlice τ hτ0.ge hτ_mono (j + 2)
        rwa [hpos0] at hc'
      have hnot_bet : ¬ (min 0 (D.pos (τ (j + 2))) < x ∧ x < max 0 (D.pos (τ (j + 2)))) := by
        intro ⟨hm1, hm2⟩
        rcases Nat.even_or_odd j with hev | hodd
        · have hx_pos : 0 < x := by
            dsimp only [x]
            obtain ⟨s, hs⟩ := hev; subst hs; simp [← two_mul, pow_mul]; linarith
          have hodd' : Odd (j + 1) := by obtain ⟨s, hs⟩ := hev; exact ⟨s, by omega⟩
          have hend_neg : D.pos (τ (j + 2)) ≤ 0 := by
            linarith [hpos_odd (j + 1) (by omega) hodd', hr_ge1 (j + 1)]
          have hmax0 : max 0 (D.pos (τ (j + 2))) = 0 := max_eq_left hend_neg
          linarith
        · have hx_neg : x < 0 := by
            dsimp only [x]
            obtain ⟨s, hs⟩ := hodd; subst hs; simp [pow_succ, pow_mul]; linarith
          have hev' : Even (j + 1) := by obtain ⟨s, hs⟩ := hodd; exact ⟨s + 1, by omega⟩
          have hend_pos : 0 ≤ D.pos (τ (j + 2)) := by
            linarith [hpos_even (j + 1) (by omega) hev', hr_ge1 (j + 1)]
          have hmin0 : min 0 (D.pos (τ (j + 2))) = 0 := min_eq_left hend_pos
          linarith
      have hpref_ge : q ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (j + 2)) x :=
        even_le_crossingCount_of_not_between hchain_pref hout_pref hnot_bet hp_le hq_even hq_le
      -- 2) Every suffix slice `k ∈ [j + 2, m + 2)` crosses `x` at least once.
      have hsuf_ge : m - j ≤ ∑ k ∈ Finset.Ico (j + 2) (m + 2),
          crossingCount (D.slice (τ k) (τ (k + 1))
            (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le k))) (hτ_mono k)) x := by
        calc
          m - j = ∑ _k ∈ Finset.Ico (j + 2) (m + 2), 1 := by simp
          _ ≤ _ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Ico] at hk
            have hout_k : x ∉ segEndpoints (D.slice (τ k) (τ (k + 1))
                (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le k)))
                (hτ_mono k)) :=
              fun hmem ↦
                hxF (D.segEndpoints_slice_subset_multiSlice τ hτ0.ge hτ_mono (by omega) hmem)
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            apply one_le_crossingCount_slice_of_between D _ (hτ_mono (k' + 1)) _ _ hout_k
            · rcases Nat.even_or_odd j with hevj | hoddj
              · have hx_eq : x = u := by
                  dsimp only [x]; obtain ⟨s, hs⟩ := hevj; subst hs; simp [← two_mul, pow_mul]
                rw [hx_eq]
                rcases Nat.even_or_odd k' with hevk | hoddk
                · have hoddk' : Odd (k' + 1) := by obtain ⟨s, hs⟩ := hevk; exact ⟨s, by omega⟩
                  have hb := hpos_odd (k' + 1) (by omega) hoddk'
                  exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hr_ge1 (k' + 1)])
                · have ha := hpos_odd k' (by omega) hoddk
                  exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hr_ge1 k'])
              · have hx_eq : x = -u := by
                  dsimp only [x]; obtain ⟨s, hs⟩ := hoddj; subst hs; simp [pow_succ, pow_mul]
                rw [hx_eq]
                rcases Nat.even_or_odd k' with hevk | hoddk
                · have hoddk' : Odd (k' + 1) := by obtain ⟨s, hs⟩ := hevk; exact ⟨s, by omega⟩
                  have hb := hpos_odd (k' + 1) (by omega) hoddk'
                  have hge : r (j + 2) ≤ r (k' + 1) :=
                    periodRadius_le_of_same_parity hr_step (by omega)
                      (by obtain ⟨s1, h1⟩ := hoddj; obtain ⟨s2, h2⟩ := hoddk'; omega)
                  exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
                · have ha := hpos_odd k' (by omega) hoddk
                  have hge : r (j + 2) ≤ r k' := by
                    have hne : k' ≠ j + 1 := by
                      obtain ⟨s1, h1⟩ := hoddj; obtain ⟨s2, h2⟩ := hoddk; omega
                    exact periodRadius_le_of_same_parity hr_step (by omega)
                      (by obtain ⟨s1, h1⟩ := hoddj; obtain ⟨s2, h2⟩ := hoddk; omega)
                  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
            · rcases Nat.even_or_odd j with hevj | hoddj
              · have hx_eq : x = u := by
                  dsimp only [x]; obtain ⟨s, hs⟩ := hevj; subst hs; simp [← two_mul, pow_mul]
                rw [hx_eq]
                rcases Nat.even_or_odd k' with hevk | hoddk
                · have ha := hpos_even k' (by omega) hevk
                  have hge : r (j + 2) ≤ r k' := by
                    have hne : k' ≠ j + 1 := by
                      obtain ⟨s1, h1⟩ := hevj; obtain ⟨s2, h2⟩ := hevk; omega
                    exact periodRadius_le_of_same_parity hr_step (by omega)
                      (by obtain ⟨s1, h1⟩ := hevj; obtain ⟨s2, h2⟩ := hevk; omega)
                  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
                · have hevk' : Even (k' + 1) := by obtain ⟨s, hs⟩ := hoddk; exact ⟨s + 1, by omega⟩
                  have hb := hpos_even (k' + 1) (by omega) hevk'
                  have hge : r (j + 2) ≤ r (k' + 1) :=
                    periodRadius_le_of_same_parity hr_step (by omega)
                      (by obtain ⟨s1, h1⟩ := hevj; obtain ⟨s2, h2⟩ := hevk'; omega)
                  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
              · have hx_eq : x = -u := by
                  dsimp only [x]; obtain ⟨s, hs⟩ := hoddj; subst hs; simp [pow_succ, pow_mul]
                rw [hx_eq]
                rcases Nat.even_or_odd k' with hevk | hoddk
                · have ha := hpos_even k' (by omega) hevk
                  exact lt_of_lt_of_le (by linarith [hr_ge1 k']) (le_max_left _ _)
                · have hevk' : Even (k' + 1) := by obtain ⟨s, hs⟩ := hoddk; exact ⟨s + 1, by omega⟩
                  have hb := hpos_even (k' + 1) (by omega) hevk'
                  exact lt_of_lt_of_le (by linarith [hr_ge1 (k' + 1)]) (le_max_right _ _)
      change q + m - j ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (m + 2)) x
      rw [hdecomp]
      omega
    -- Pack all inner + outer intervals on both sides via two-sided interval packing.
    let nP : ℕ := m / 2 + 2
    let nN : ℕ := (m + 1) / 2 + 1
    let loP : ℕ → ℝ := fun k ↦ match k with
      | 0 => 0
      | s + 1 => r (2 * s) + 2 * ε
    let hiP : ℕ → ℝ := fun k ↦ match k with
      | 0 => 1 - 2 * ε
      | s + 1 => max (r (2 * s) + 2 * ε) (r (2 * s + 2) - 2 * ε)
    let wP : ℕ → ℕ := fun k ↦ match k with
      | 0 => m + 2
      | s + 1 => q + m - 2 * s
    let loN : ℕ → ℝ := fun k ↦ match k with
      | 0 => 0
      | s + 1 => r (2 * s + 1) + 2 * ε
    let hiN : ℕ → ℝ := fun k ↦ match k with
      | 0 => 1 - 2 * ε
      | s + 1 => max (r (2 * s + 1) + 2 * ε) (r (2 * s + 3) - 2 * ε)
    let wN : ℕ → ℕ := fun k ↦ match k with
      | 0 => m + 1
      | s + 1 => q + m - (2 * s + 1)
    have hpack := sum_pos_and_neg_intervals_le_totalDuration L F (Finset.Subset.refl F)
      nN nP loN hiN loP hiP wN wP
      (fun k _ ↦ by
        cases k with
        | zero => dsimp only [loN, hiN]; constructor <;> linarith
        | succ s =>
          dsimp only [loN, hiN]
          exact ⟨by linarith [hr_ge1 (2 * s + 1)], le_max_left _ _⟩)
      (fun k _ ↦ by
        cases k with
        | zero =>
          dsimp only [hiN, loN]
          have : r 1 = 1 := periodRadius_one B
          linarith
        | succ s =>
          dsimp only [hiN, loN]
          have hlt : r (2 * s + 1) ≤ r (2 * s + 3) := (hr_step (2 * s + 1)).le
          have hidx : 2 * (s + 1) + 1 = 2 * s + 3 := by omega
          rw [hidx]
          exact max_le (by linarith) (by linarith))
      (fun k _ ↦ by
        cases k with
        | zero => dsimp only [loP, hiP]; constructor <;> linarith
        | succ s => dsimp only [loP, hiP]; exact ⟨by linarith [hr_ge1 (2 * s)], le_max_left _ _⟩)
      (fun k _ ↦ by
        cases k with
        | zero =>
          dsimp only [hiP, loP]
          have : r 0 = 1 := periodRadius_zero B
          linarith
        | succ s =>
          dsimp only [hiP, loP]
          have hlt : r (2 * s) ≤ r (2 * s + 2) := (hr_step (2 * s)).le
          have hidx : 2 * (s + 1) = 2 * s + 2 := by omega
          rw [hidx]
          exact max_le (by linarith) (by linarith))
      (fun k hk x hx1 hx2 hxF ↦ by
        cases k with
        | zero =>
          dsimp only [loN, hiN, wN] at hx1 hx2 ⊢
          have hdec := D.crossingCount_multiSlice_ge_prefix_add_sum τ hτ0.ge hτ_mono
            (show 1 ≤ m + 2 by omega) x
          change m + 1 ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (m + 2)) x
          rw [hdec]
          have hsum : m + 1 ≤ ∑ j ∈ Finset.Ico 1 (m + 2),
              crossingCount (D.slice (τ j) (τ (j + 1))
                (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le j)))
                (hτ_mono j)) x := by
            calc
              m + 1 = ∑ _j ∈ Finset.Ico 1 (m + 2), 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun j hj ↦ by
                rw [Finset.mem_Ico] at hj
                exact hinner_slice j hj.1 (by omega) x hx1 (by linarith) hxF
          omega
        | succ s =>
          dsimp only [loN, hiN, wN] at hx1 hx2 ⊢
          have hu1 : r (2 * s + 1) + 2 * ε < -x := by linarith
          have hu_max : -x < max (r (2 * s + 1) + 2 * ε) (r (2 * s + 3) - 2 * ε) := by linarith
          have hu2 : -x < r (2 * s + 3) - 2 * ε :=
            (lt_max_iff.mp hu_max).resolve_left (not_lt.mpr hu1.le)
          have hx_eq : (-1 : ℝ) ^ (2 * s + 1) * (-x) = x := by simp [pow_succ, pow_mul]
          have h := houter_cross (2 * s + 1) (by omega) (-x) hu1 hu2 (by rwa [hx_eq])
          rwa [hx_eq] at h)
      (fun k hk x hx1 hx2 hxF ↦ by
        cases k with
        | zero =>
          dsimp only [loP, hiP, wP] at hx1 hx2 ⊢
          have hdec := D.crossingCount_multiSlice_ge_prefix_add_sum τ hτ0.ge hτ_mono
            (show 1 ≤ m + 2 by omega) x
          change m + 2 ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono (m + 2)) x
          rw [hdec]
          have h0_cross : 1 ≤ crossingCount (D.multiSlice τ hτ0.ge hτ_mono 1) x := by
            have hchain0 : IsChain (D.multiSlice τ hτ0.ge hτ_mono 1) 0 (D.pos (τ 1)) := by
              have hc' := D.isChain_multiSlice τ hτ0.ge hτ_mono 1
              rwa [hpos0] at hc'
            have hout0 : x ∉ segEndpoints (D.multiSlice τ hτ0.ge hτ_mono 1) := fun hm ↦
              hxF (D.segEndpoints_multiSlice_mono τ hτ0.ge hτ_mono (by omega) hm)
            have hpos0' := hpos_even 0 (by omega) ⟨0, rfl⟩
            have hodd0 : Odd (crossingCount (D.multiSlice τ hτ0.ge hτ_mono 1) x) :=
              (odd_crossingCount_iff hchain0 hout0).mpr
                ⟨lt_of_le_of_lt (min_le_left _ _) hx1,
                  lt_of_lt_of_le (by linarith [hr_ge1 0]) (le_max_right _ _)⟩
            obtain ⟨z, hz⟩ := hodd0; omega
          have hsum : m + 1 ≤ ∑ j ∈ Finset.Ico 1 (m + 2),
              crossingCount (D.slice (τ j) (τ (j + 1))
                (le_trans hτ0.ge (monotone_nat_of_le_succ hτ_mono (Nat.zero_le j)))
                (hτ_mono j)) x := by
            calc
              m + 1 = ∑ _j ∈ Finset.Ico 1 (m + 2), 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun j hj ↦ by
                rw [Finset.mem_Ico] at hj
                exact hinner_slice j hj.1 (by omega) x (by linarith) hx2 hxF
          omega
        | succ s =>
          dsimp only [loP, hiP, wP] at hx1 hx2 ⊢
          have hu1 : r (2 * s) + 2 * ε < x := hx1
          have hu2 : x < r (2 * s + 2) - 2 * ε :=
            (lt_max_iff.mp hx2).resolve_left (not_lt.mpr hu1.le)
          have hx_eq : (-1 : ℝ) ^ (2 * s) * x = x := by simp [pow_mul]
          have h := houter_cross (2 * s) (by omega) x hu1 hu2 (by rwa [hx_eq])
          rwa [hx_eq] at h)
    -- Lower bound the LHS of `hpack` by dropping `max` and combining even + odd sums.
    rw [hL_dur] at hpack
    have hsplitN : ∑ k ∈ Finset.range nN, (wN k : ℝ) * (hiN k - loN k) =
        ((m + 1 : ℕ) : ℝ) * (1 - 2 * ε) +
          ∑ s ∈ Finset.range ((m + 1) / 2),
            ((q + m - (2 * s + 1) : ℕ) : ℝ) *
              (max (r (2 * s + 1) + 2 * ε) (r (2 * s + 3) - 2 * ε) - (r (2 * s + 1) + 2 * ε)) := by
      rw [Finset.sum_range_succ']
      dsimp only [wN, hiN, loN]
      ring
    have hsplitP : ∑ k ∈ Finset.range nP, (wP k : ℝ) * (hiP k - loP k) =
        ((m + 2 : ℕ) : ℝ) * (1 - 2 * ε) +
          ∑ s ∈ Finset.range (m / 2 + 1),
            ((q + m - 2 * s : ℕ) : ℝ) *
              (max (r (2 * s) + 2 * ε) (r (2 * s + 2) - 2 * ε) - (r (2 * s) + 2 * ε)) := by
      rw [Finset.sum_range_succ']
      dsimp only [wP, hiP, loP]
      ring
    have hlowN : ∑ s ∈ Finset.range ((m + 1) / 2),
        ((q + m - (2 * s + 1) : ℕ) : ℝ) * (r (2 * s + 3) - r (2 * s + 1) - 4 * ε) ≤
        ∑ s ∈ Finset.range ((m + 1) / 2),
          ((q + m - (2 * s + 1) : ℕ) : ℝ) *
            (max (r (2 * s + 1) + 2 * ε) (r (2 * s + 3) - 2 * ε) - (r (2 * s + 1) + 2 * ε)) := by
      refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith [le_max_right (r (2 * s + 1) + 2 * ε) (r (2 * s + 3) - 2 * ε)]
    have hlowP : ∑ s ∈ Finset.range (m / 2 + 1),
        ((q + m - 2 * s : ℕ) : ℝ) * (r (2 * s + 2) - r (2 * s) - 4 * ε) ≤
        ∑ s ∈ Finset.range (m / 2 + 1),
          ((q + m - 2 * s : ℕ) : ℝ) *
            (max (r (2 * s) + 2 * ε) (r (2 * s + 2) - 2 * ε) - (r (2 * s) + 2 * ε)) := by
      refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith [le_max_right (r (2 * s) + 2 * ε) (r (2 * s + 2) - 2 * ε)]
    have hcomb := sum_even_add_sum_odd
      (fun j ↦ ((q + m - j : ℕ) : ℝ) * (r (j + 2) - r j - 4 * ε)) m
    have hcomb_split :
        ∑ j ∈ Finset.range (m + 1), ((q + m - j : ℕ) : ℝ) * (r (j + 2) - r j - 4 * ε) =
          ∑ j ∈ Finset.range (m + 1), ((q + m - j : ℕ) : ℝ) * (r (j + 2) - r j) -
            4 * ε * ∑ j ∈ Finset.range (m + 1), ((q + m - j : ℕ) : ℝ) := by
      have hterm : ∀ j, ((q + m - j : ℕ) : ℝ) * (r (j + 2) - r j - 4 * ε) =
          ((q + m - j : ℕ) : ℝ) * (r (j + 2) - r j) - 4 * ε * ((q + m - j : ℕ) : ℝ) :=
        fun j ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have herr_sum : ∑ j ∈ Finset.range (m + 1), ((q + m - j : ℕ) : ℝ) ≤
        ((q + m + 2 : ℕ) : ℝ) * ((m : ℝ) + 1) := by
      calc
        ∑ j ∈ Finset.range (m + 1), ((q + m - j : ℕ) : ℝ)
            ≤ ∑ _j ∈ Finset.range (m + 1), ((q + m + 2 : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact_mod_cast (show q + m - j ≤ q + m + 2 by omega)
        _ = ((m + 1 : ℕ) : ℝ) * ((q + m + 2 : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((q + m + 2 : ℕ) : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
    have hinner_err :
        ((m + 1 : ℕ) : ℝ) * (1 - 2 * ε) + ((m + 2 : ℕ) : ℝ) * (1 - 2 * ε) ≥
          (2 * (m : ℝ) + 3) - 4 * ((q + m + 2 : ℕ) : ℝ) * 2 * ε := by
      have h1 : ((m + 1 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ) = 2 * (m : ℝ) + 3 := by push_cast; ring
      have h2 : (2 * (m : ℝ) + 3) ≤ 4 * ((q + m + 2 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    nlinarith
  by_contra hgt
  push Not at hgt
  set K : ℝ := 4 * ((q + m + 2 : ℕ) : ℝ) * ((m : ℝ) + 3) + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  set gap : ℝ :=
    (2 * (m : ℝ) + 3) +
      ∑ j ∈ Finset.range (m + 1), ((q + m - j : ℕ) : ℝ) * (r (j + 2) - r j) - t (m + 1)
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

/-- Telescoping identity for the unified crossing bound (for `m ≥ 1`):
`(2m + 3) + ∑_{j=0}^m (q + m - j)(r_{j+2} - r_j) =
  q r_{m+2} + (q + 1) r_{m+1} + 2 ∑_{j=0}^{m-2} r_{j+2} - 2(q - 2)`. -/
private lemma telescope_unified_bound (r : ℕ → ℝ) (hr0 : r 0 = 1) (hr1 : r 1 = 1) (q m : ℕ) :
    (2 * ((m + 1 : ℕ) : ℝ) + 3) +
      ∑ j ∈ Finset.range (m + 2), ((q + (m + 1) - j : ℕ) : ℝ) * (r (j + 2) - r j) =
      (q : ℝ) * r (m + 3) + ((q : ℝ) + 1) * r (m + 2) +
        2 * ∑ j ∈ Finset.range m, r (j + 2) - 2 * ((q : ℝ) - 2) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hr0, hr1]
    ring
  | succ m ih =>
    have hsplit :
        ∑ j ∈ Finset.range (m + 3), ((q + (m + 2) - j : ℕ) : ℝ) * (r (j + 2) - r j) =
          (q : ℝ) * (r (m + 4) - r (m + 2)) +
            ∑ j ∈ Finset.range (m + 2), ((q + (m + 1) - j : ℕ) : ℝ) * (r (j + 2) - r j) +
            ∑ j ∈ Finset.range (m + 2), (r (j + 2) - r j) := by
      rw [Finset.sum_range_succ]
      have hlast : q + (m + 2) - (m + 2) = q := by omega
      rw [hlast]
      have hterm : ∀ j ∈ Finset.range (m + 2),
          ((q + (m + 2) - j : ℕ) : ℝ) * (r (j + 2) - r j) =
            ((q + (m + 1) - j : ℕ) : ℝ) * (r (j + 2) - r j) + (r (j + 2) - r j) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hsucc : q + (m + 2) - j = (q + (m + 1) - j) + 1 := by omega
        rw [hsucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      ring
    rw [hsplit, sum_radii_diff r hr0 hr1 (m + 2),
      Finset.sum_range_succ (f := fun j ↦ r (j + 2)) m]
    have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hidx1 : m + 1 + 3 = m + 4 := by omega
    have hidx2 : m + 1 + 2 = m + 3 := by omega
    have hidx3 : m + 2 + 1 = m + 3 := by omega
    rw [hcast, hidx1, hidx2, hidx3]
    linarith

/-! ### Lemma 3: Minimum Exponential Growth (`lem:min_x_growth`) -/

/-- **Lemma 3** (`lem:min_x_growth`, `main.tex:665-668`): if `A` has competitive ratio at most `c`,
then `2 < c` and the extracted period radii `|x_i| = periodRadius (normalizeSide A) (i + 2)`
satisfy `|x_i| ≥ (2 / c) * (c / (c - 2))^i` for all `i : ℕ`. -/
theorem min_x_growth {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) {c : ℝ}
    (hc : 0 ≤ c) (hcr : competitiveRatio A ≤ ENNReal.ofReal c) :
    2 < c ∧
      ∀ i : ℕ, (2 / c) * (c / (c - 2)) ^ i ≤ periodRadius (normalizeSide A) (i + 2) := by
  set B := normalizeSide A
  obtain ⟨_, hinv⟩ := period_invariants hp A hc hcr
  set r := periodRadius B
  set t := periodTime B
  have hr_ge1 : ∀ k, 1 ≤ r k := fun k ↦ (hinv k).2.1
  have ht_mono : Monotone t := monotone_nat_of_le_succ fun k ↦ by
    linarith [(hinv k).2.2.2.1, hr_ge1 k, hr_ge1 (k + 1)]
  have hcr1 : ∀ k, t k ≤ c * r k := fun k ↦ (hinv k).2.2.2.2.2.2.2.2
  have hq2_even : Even (2 : ℕ) := ⟨1, rfl⟩
  have hq2_le : 2 ≤ p + 1 := by omega
  -- Base bound at `m = 0`: `2 * r 2 + 1 ≤ t 1 ≤ t 2 ≤ c * r 2`, hence `2 < c`.
  have hm0 := periodTime_ge_crossing_bound hp A hc hcr hq2_even hq2_le 0
  simp only [Nat.cast_zero, mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.add_zero, Nat.sub_zero, periodRadius_zero] at hm0
  change 3 + (2 : ℝ) * (r 2 - 1) ≤ t 1 at hm0
  have ht12 : t 1 ≤ t 2 := ht_mono (by omega)
  have hcr2 : t 2 ≤ c * r 2 := hcr1 2
  have hc_gt2 : 2 < c := by
    have hr2_pos : 0 < r 2 := by linarith [hr_ge1 2]
    nlinarith
  refine ⟨hc_gt2, ?_⟩
  -- Key recurrence `main.tex:673`: `2 * ∑_{j ≤ i} r (j + 2) ≤ c * r (i + 2)` for all `i`.
  have hsum_le : ∀ i : ℕ, 2 * ∑ j ∈ Finset.range (i + 1), r (j + 2) ≤ c * r (i + 2) := by
    intro i
    cases i with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      linarith
    | succ i' =>
      have hbd := periodTime_ge_crossing_bound hp A hc hcr hq2_even hq2_le (i' + 1)
      change 2 * ((i' + 1 : ℕ) : ℝ) + 3 +
          ∑ j ∈ Finset.range (i' + 2), ((2 + (i' + 1) - j : ℕ) : ℝ) * (r (j + 2) - r j) ≤
        t (i' + 2) at hbd
      have htel := telescope_unified_bound r (periodRadius_zero B) (periodRadius_one B) 2 i'
      have ht_le : t (i' + 2) ≤ t (i' + 3) := ht_mono (by omega)
      have hcr_i : t (i' + 3) ≤ c * r (i' + 3) := hcr1 (i' + 3)
      have hsum_eq : ∑ j ∈ Finset.range (i' + 2), r (j + 2) =
          ∑ j ∈ Finset.range i', r (j + 2) + r (i' + 2) + r (i' + 3) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hr_pos : 0 ≤ r (i' + 2) := by linarith [hr_ge1 (i' + 2)]
      have hidx : i' + 1 + 2 = i' + 3 := by omega
      have hidx1 : i' + 1 + 1 = i' + 2 := by omega
      have hi'_cast : ((i' + 1 : ℕ) : ℝ) = (i' : ℝ) + 1 := by push_cast; ring
      rw [hi'_cast] at hbd
      rw [hidx, hidx1]
      norm_num at htel
      linarith
  -- Induction on `i` (`main.tex:676`): `(c / (c - 2)) ^ i ≤ ∑_{j ≤ i} r (j + 2)`.
  have hS_ge : ∀ i : ℕ, (c / (c - 2)) ^ i ≤ ∑ j ∈ Finset.range (i + 1), r (j + 2) := by
    intro i
    induction i with
    | zero =>
      simp only [pow_zero, zero_add, Finset.range_one, Finset.sum_singleton]
      exact hr_ge1 2
    | succ i ih =>
      have h1 := hsum_le (i + 1)
      rw [Finset.sum_range_succ] at h1 ⊢
      have hcm2 : 0 < c - 2 := by linarith
      have hstep : c * ∑ j ∈ Finset.range (i + 1), r (j + 2) ≤
          (c - 2) * (∑ j ∈ Finset.range (i + 1), r (j + 2) + r (i + 3)) := by linarith
      have hdiv : (c / (c - 2)) * ∑ j ∈ Finset.range (i + 1), r (j + 2) ≤
          ∑ j ∈ Finset.range (i + 1), r (j + 2) + r (i + 3) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hcm2]
        linarith
      have hmul : (c / (c - 2)) ^ (i + 1) ≤
          (c / (c - 2)) * ∑ j ∈ Finset.range (i + 1), r (j + 2) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ih (by positivity)
      linarith
  intro i
  have h1 := hsum_le i
  have h2 := hS_ge i
  have hc0 : 0 < c := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
  nlinarith

/-! ### Theorem 3: Matching Lower Bound for Odd `p` (`thm:odd_lowbound`) -/

/-- **Theorem 3** (`thm:odd_lowbound`, `main.tex:615-617`): for odd `p`, no algorithm achieves
competitive ratio strictly below `oddOptCR p = 2p + 3 + √(8(p + 1))`. -/
theorem odd_lowbound {p : ℕ} (hp : Odd p) (A : SearchAlgorithm p) :
    ENNReal.ofReal (oddOptCR p) ≤ competitiveRatio A := by
  by_contra hlt
  push Not at hlt
  have hcr_ne_top : competitiveRatio A ≠ ⊤ := ne_top_of_lt hlt
  set c : ℝ := (competitiveRatio A).toReal
  have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
  have hc_eq : ENNReal.ofReal c = competitiveRatio A := ENNReal.ofReal_toReal hcr_ne_top
  have hC_pos : 0 < oddOptCR p := by
    linarith [oddOptCR_ge_two_mul_add_three p]
  have hc_lt : c < oddOptCR p := by
    rw [← hc_eq] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).mp hlt
  -- Ensure `d := (c - (2p + 3)) / √(p + 1) < √8` and `0 < d` (by raising `c` if needed).
  set c' : ℝ := max c (2 * (p : ℝ) + 3 + Real.sqrt ((p : ℝ) + 1))
  have hc'_ge : c ≤ c' := le_max_left _ _
  have hc'_nn : 0 ≤ c' := le_trans hc_nn hc'_ge
  have hcr' : competitiveRatio A ≤ ENNReal.ofReal c' :=
    hc_eq ▸ ENNReal.ofReal_le_ofReal hc'_ge
  have hc'_lt : c' < oddOptCR p := max_lt hc_lt (oddOptCR_gt_add_sqrt p)
  set B := normalizeSide A
  obtain ⟨_, hinv⟩ := period_invariants hp.pos A hc'_nn hcr'
  set r := periodRadius B
  set t := periodTime B
  have hr_gt1 : ∀ j, 1 < r (j + 2) := fun j ↦ by
    have h1 := (hinv j).2.2.1
    have h2 := (hinv j).2.1
    linarith
  have hcr1 : ∀ k, t k ≤ c' * r k := fun k ↦ (hinv k).2.2.2.2.2.2.2.2
  have hq_even : Even (p + 1) := by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩
  -- Define shifted positive cumulative sequence `u n := ∑_{j < n + p} r (j + 2) - (p - 1)`.
  let u : ℕ → ℝ := fun n ↦ (∑ j ∈ Finset.range (n + p), r (j + 2)) - ((p : ℝ) - 1)
  have hu_pos : ∀ n : ℕ, 0 < u n := by
    intro n
    dsimp only [u]
    have hsum_gt : ((n + p : ℕ) : ℝ) < ∑ j ∈ Finset.range (n + p), r (j + 2) := by
      have hne : (Finset.range (n + p)).Nonempty :=
        Finset.nonempty_range_iff.mpr (by have := hp.pos; omega)
      calc
        ((n + p : ℕ) : ℝ) = ∑ _j ∈ Finset.range (n + p), (1 : ℝ) := by simp
        _ < ∑ j ∈ Finset.range (n + p), r (j + 2) :=
          Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hr_gt1 j
    push_cast at hsum_gt
    linarith
  set d : ℝ := (c' - (2 * (p : ℝ) + 3)) / Real.sqrt ((p : ℝ) + 1)
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hs_pos : 0 < Real.sqrt ((p : ℝ) + 1) := Real.sqrt_pos.mpr hp1
  have hs_sq : Real.sqrt ((p : ℝ) + 1) ^ 2 = (p : ℝ) + 1 := Real.sq_sqrt hp1.le
  have hd_pos : 0 < d := by
    dsimp only [d]
    refine div_pos ?_ hs_pos
    have hge : 2 * (p : ℝ) + 3 + Real.sqrt ((p : ℝ) + 1) ≤ c' := le_max_right _ _
    linarith
  have hd_sq_lt8 : d ^ 2 < 8 := by
    have hd_lt : d < Real.sqrt 8 := sub_div_sqrt_lt_sqrt_eight_of_lt_oddOptCR hc'_lt
    have hsq : d ^ 2 < (Real.sqrt 8) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  set a : ℝ := d / Real.sqrt ((p : ℝ) + 1) + 2
  set b : ℝ := 2 / ((p : ℝ) + 1) + d / Real.sqrt ((p : ℝ) + 1) + 1
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hdisc : a ^ 2 - 4 * b < 0 := by
    dsimp only [a, b]
    have hEq :
        (d / Real.sqrt ((p : ℝ) + 1) + 2) ^ 2 -
            4 * (2 / ((p : ℝ) + 1) + d / Real.sqrt ((p : ℝ) + 1) + 1) =
          (d ^ 2 - 8) / ((p : ℝ) + 1) := by
      rw [add_sq, div_pow, hs_sq]
      ring
    rw [hEq]
    exact div_neg_of_neg_of_pos (by linarith) hp1
  have hrec : ∀ n : ℕ, u (n + 2) ≤ a * u (n + 1) - b * u n := by
    intro n
    set i : ℕ := n + p
    have hbd := periodTime_ge_crossing_bound hp.pos A hc'_nn hcr' hq_even le_rfl (i + 1)
    change 2 * ((i + 1 : ℕ) : ℝ) + 3 +
        ∑ j ∈ Finset.range (i + 2), ((p + 1 + (i + 1) - j : ℕ) : ℝ) * (r (j + 2) - r j) ≤
      t (i + 2) at hbd
    have htel := telescope_unified_bound r (periodRadius_zero B) (periodRadius_one B) (p + 1) i
    have hcr_i : t (i + 2) ≤ c' * r (i + 2) := hcr1 (i + 2)
    have hcomb :
        ((p : ℝ) + 1) * r (i + 3) + ((p : ℝ) + 2) * r (i + 2) +
          2 * ∑ j ∈ Finset.range i, r (j + 2) - 2 * ((p : ℝ) - 1) ≤ c' * r (i + 2) := by
      have hp_cast : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
      rw [hp_cast] at htel
      linarith
    have hc'_eq : c' = 2 * (p : ℝ) + 3 + d * Real.sqrt ((p : ℝ) + 1) := by
      dsimp only [d]
      field_simp [hs_pos.ne']
      ring
    have hu_diff1 : r (i + 2) = u (n + 1) - u n := by
      dsimp only [u, i]
      rw [show n + 1 + p = (n + p) + 1 by omega, Finset.sum_range_succ]
      ring
    have hu_diff2 : r (i + 3) = u (n + 2) - u (n + 1) := by
      dsimp only [u, i]
      rw [show n + 2 + p = (n + 1 + p) + 1 by omega, Finset.sum_range_succ,
        show n + 1 + p + 2 = n + p + 3 by omega]
      ring
    have hu_sum : ∑ j ∈ Finset.range i, r (j + 2) - ((p : ℝ) - 1) = u n := rfl
    have hstep :
        ((p : ℝ) + 1) * (u (n + 2) - 2 * u (n + 1) + u n) + 2 * u n ≤
          d * Real.sqrt ((p : ℝ) + 1) * (u (n + 1) - u n) := by
      rw [hc'_eq] at hcomb
      rw [hu_diff1, hu_diff2] at hcomb
      linarith
    have hdiv :
        u (n + 2) - 2 * u (n + 1) + u n + (2 / ((p : ℝ) + 1)) * u n ≤
          (d / Real.sqrt ((p : ℝ) + 1)) * (u (n + 1) - u n) := by
      have hmul :
          ((p : ℝ) + 1) * (u (n + 2) - 2 * u (n + 1) + u n + (2 / ((p : ℝ) + 1)) * u n) ≤
            ((p : ℝ) + 1) * ((d / Real.sqrt ((p : ℝ) + 1)) * (u (n + 1) - u n)) := by
        have hL :
            ((p : ℝ) + 1) * (u (n + 2) - 2 * u (n + 1) + u n + (2 / ((p : ℝ) + 1)) * u n) =
              ((p : ℝ) + 1) * (u (n + 2) - 2 * u (n + 1) + u n) + 2 * u n := by
          field_simp [hp1.ne']
        have hR :
            ((p : ℝ) + 1) * ((d / Real.sqrt ((p : ℝ) + 1)) * (u (n + 1) - u n)) =
              d * Real.sqrt ((p : ℝ) + 1) * (u (n + 1) - u n) := by
          calc
            ((p : ℝ) + 1) * ((d / Real.sqrt ((p : ℝ) + 1)) * (u (n + 1) - u n))
                = Real.sqrt ((p : ℝ) + 1) ^ 2 *
                    ((d / Real.sqrt ((p : ℝ) + 1)) * (u (n + 1) - u n)) := by rw [hs_sq]
            _ = d * Real.sqrt ((p : ℝ) + 1) * (u (n + 1) - u n) := by
                  field_simp [hs_pos.ne']
        linarith
      exact le_of_mul_le_mul_left hmul hp1
    dsimp only [a, b]
    linarith
  exact general_becknewman ha_pos hb_pos hdisc u hu_pos hrec

end Papers.arxiv_2502_07000
