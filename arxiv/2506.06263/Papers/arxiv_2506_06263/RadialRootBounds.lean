module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Dynamics of rotationally invariant polynomial root sets under iterated differentiations",
   arXiv:2506.06263, https://arxiv.org/abs/2506.06263. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2506_06263.RadialConstruction

import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# Quantitative Upper and Lower Bounds for Radial Derivative Roots

Formalization under standard Lean axioms of the consecutive-ratio parameter
$\alpha = \max_{1 \le j \le n-1} r_j / r_{j+1}$, the upper-bound estimate
(Lemma 4.3), the lower-bound estimate (Lemma 4.4), and the
$m$-th derivative radial root bounds for $P_{n,m}^{(m)}$ (Lemma 4.5).

## Main declarations

- `Papers.arxiv_2506_06263.consecutiveRatioBound`: maximum consecutive radius ratio
  $\max_{1 \le j \le n-1} r_j / r_{j+1}$ for $r \in \mathrm{StrictOrderedPosTuple}\,n$.
- `Papers.arxiv_2506_06263.radialStepSortedRoots_upper_bound`,
  `Papers.arxiv_2506_06263.radialZeroStepSortedRoots_upper_bound`: upper bounds
  $\min(1, j / ((j+1)(1 - \alpha))) r_j$ on the roots of $S$ and $Q'$ (Lemma 4.3).
- `Papers.arxiv_2506_06263.logNeg`, `Papers.arxiv_2506_06263.lowerBoundFactor`,
  `Papers.arxiv_2506_06263.radialStepSortedRoots_lower_bound`,
  `Papers.arxiv_2506_06263.radialZeroStepSortedRoots_lower_bound`: lower bounds
  $\beta(j, \alpha) r_j$ on the roots of $S$ and $Q'$ (Lemma 4.4).
- `Papers.arxiv_2506_06263.posTuplePow`, `Papers.arxiv_2506_06263.mthDerivRadialRadii`,
  `Papers.arxiv_2506_06263.derivative_m_radialPoly_eq`,
  `Papers.arxiv_2506_06263.mthDerivRadialRadii_upper_bound`,
  `Papers.arxiv_2506_06263.mthDerivRadialRadii_lower_bound`: factorization of $P_{n,m}^{(m)}$ and
  upper/lower bounds on the radial roots $(R_j^{(n)})_{1 \le j \le n-1}$
  (Lemma 4.5).
-/

public section

noncomputable section

open Polynomial Set

namespace Papers.arxiv_2506_06263

/-! ### Consecutive radius ratio bound $\alpha$ and geometric-ratio helpers -/

section RatioBound

/-- Embed a `StrictOrderedPosTuple n` into `PosOrderedTuple n`. -/
private def toPosOrderedTuple {n : ℕ} (r : StrictOrderedPosTuple n) : PosOrderedTuple n :=
  ⟨r.1, ⟨r.2.1.monotone, r.2.2⟩⟩

/-- Maximum consecutive ratio $\alpha = \max_{1 \le j \le n-1} r_j / r_{j+1}$ for a strictly
increasing positive radius tuple `r : StrictOrderedPosTuple n` (defined as `0` when `n < 2`). -/
def consecutiveRatioBound {n : ℕ} (r : StrictOrderedPosTuple n) : ℝ :=
  if h : 2 ≤ n then
    Finset.sup' (Finset.univ : Finset (Fin (n - 1))) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j ↦ r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩)
  else 0

/-- Definitional unfolding of `consecutiveRatioBound`. -/
theorem consecutiveRatioBound_def {n : ℕ} (r : StrictOrderedPosTuple n) :
    consecutiveRatioBound r =
      if h : 2 ≤ n then
        Finset.sup' (Finset.univ : Finset (Fin (n - 1))) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun j ↦ r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩)
      else 0 := (rfl)

/-- `consecutiveRatioBound r` is nonnegative. -/
theorem consecutiveRatioBound_nonneg {n : ℕ} (r : StrictOrderedPosTuple n) :
    0 ≤ consecutiveRatioBound r := by
  rw [consecutiveRatioBound_def]
  split_ifs with h
  · let j₀ : Fin (n - 1) := ⟨0, by omega⟩
    exact (div_nonneg (r.2.2 _).le (r.2.2 _).le).trans (Finset.le_sup'
      (fun j : Fin (n - 1) ↦ r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩)
      (Finset.mem_univ j₀))
  · exact le_rfl

/-- `consecutiveRatioBound r` is strictly positive whenever `2 ≤ n`. -/
theorem consecutiveRatioBound_pos {n : ℕ} (hn : 2 ≤ n) (r : StrictOrderedPosTuple n) :
    0 < consecutiveRatioBound r := by
  rw [consecutiveRatioBound_def]
  split_ifs
  let j₀ : Fin (n - 1) := ⟨0, by omega⟩
  exact lt_of_lt_of_le (div_pos (r.2.2 _) (r.2.2 _)) (Finset.le_sup'
    (fun j : Fin (n - 1) ↦ r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩)
    (Finset.mem_univ j₀))

/-- `consecutiveRatioBound r` is strictly less than `1`. -/
theorem consecutiveRatioBound_lt_one {n : ℕ} (r : StrictOrderedPosTuple n) :
    consecutiveRatioBound r < 1 := by
  rw [consecutiveRatioBound_def]
  split_ifs with h
  · rw [Finset.sup'_lt_iff ⟨⟨0, by omega⟩, Finset.mem_univ _⟩]
    intro j _
    rw [div_lt_one (r.2.2 _)]
    exact r.2.1 (Fin.mk_lt_mk.mpr (by omega))
  · exact zero_lt_one

/-- Each consecutive ratio `r_j / r_{j+1}` is bounded above by `consecutiveRatioBound r`. -/
theorem div_le_consecutiveRatioBound {n : ℕ} (r : StrictOrderedPosTuple n) (j : Fin (n - 1)) :
    r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩ ≤ consecutiveRatioBound r := by
  have hn : 2 ≤ n := by have := j.isLt; omega
  rw [consecutiveRatioBound_def]
  split_ifs
  exact Finset.le_sup'
    (fun i : Fin (n - 1) ↦ r.1 ⟨i.val, by omega⟩ / r.1 ⟨i.val + 1, by omega⟩)
    (Finset.mem_univ j)

/-- Each entry satisfies `r_j ≤ consecutiveRatioBound r * r_{j+1}`. -/
theorem le_consecutiveRatioBound_mul {n : ℕ} (r : StrictOrderedPosTuple n) (j : Fin (n - 1)) :
    r.1 ⟨j.val, by omega⟩ ≤ consecutiveRatioBound r * r.1 ⟨j.val + 1, by omega⟩ :=
  (div_le_iff₀ (r.2.2 _)).mp (div_le_consecutiveRatioBound r j)

/-- Geometric comparison `r_i ≤ α ^ (j - i) * r_j` for `i ≤ j < n` from consecutive ratio bounds. -/
private lemma le_pow_mul_of_ratio_le {n : ℕ} (r : StrictOrderedPosTuple n) {α : ℝ}
    (hα0 : 0 ≤ α)
    (hα : ∀ j : Fin (n - 1), r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩ ≤ α)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    r.1 ⟨i, by omega⟩ ≤ α ^ (j - i) * r.1 ⟨j, hj⟩ := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hstep : r.1 ⟨k, by omega⟩ ≤ α * r.1 ⟨k + 1, hj⟩ :=
        (div_le_iff₀ (r.2.2 _)).mp (hα ⟨k, by omega⟩)
      calc r.1 ⟨i, by omega⟩
          ≤ α ^ (k - i) * r.1 ⟨k, by omega⟩ := ih (by omega) (by omega)
        _ ≤ α ^ (k - i) * (α * r.1 ⟨k + 1, hj⟩) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hα0 _)
        _ = α ^ (k + 1 - i) * r.1 ⟨k + 1, hj⟩ := by
            have hexp : k + 1 - i = (k - i) + 1 := by omega
            rw [hexp, pow_succ]; ring

/-- Prefix sum bound `∑ i : Fin (p + 1), r_i ≤ r_p / (1 - α)` for `p < n` and `0 ≤ α < 1`. -/
private lemma sum_prefix_le_div_one_sub {n : ℕ} (r : StrictOrderedPosTuple n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hα : ∀ j : Fin (n - 1), r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩ ≤ α)
    {p : ℕ} (hp : p < n) :
    (∑ i : Fin (p + 1), r.1 ⟨i.val, by omega⟩) ≤ r.1 ⟨p, hp⟩ / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  calc ∑ i : Fin (p + 1), r.1 ⟨i.val, by omega⟩
      ≤ ∑ i : Fin (p + 1), α ^ (p - i.val) * r.1 ⟨p, hp⟩ :=
        Finset.sum_le_sum fun i _ ↦
          le_pow_mul_of_ratio_le r hα0 hα (Nat.lt_succ_iff.mp i.isLt) hp
    _ = (∑ i : Fin (p + 1), α ^ (p - i.val)) * r.1 ⟨p, hp⟩ := (Finset.sum_mul _ _ _).symm
    _ = (∑ d : Fin (p + 1), α ^ d.val) * r.1 ⟨p, hp⟩ := by
        congr 1
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
          (Equiv.sum_comp Fin.revPerm (fun d : Fin (p + 1) ↦ α ^ d.val))
        simp [Fin.val_rev]
    _ = (∑ d ∈ Finset.range (p + 1), α ^ d) * r.1 ⟨p, hp⟩ := by
        rw [Fin.sum_univ_eq_sum_range]
    _ ≤ (1 / (1 - α)) * r.1 ⟨p, hp⟩ := by
        refine mul_le_mul_of_nonneg_right ?_ (r.2.2 ⟨p, hp⟩).le
        have hgeom : (α ^ (p + 1) - 1) / (α - 1) = (1 - α ^ (p + 1)) / (1 - α) := by
          rw [← neg_div_neg_eq]
          ring
        rw [geom_sum_eq hα1.ne, hgeom, div_le_div_iff₀ h1α h1α]
        have hpow_nonneg : 0 ≤ α ^ (p + 1) := pow_nonneg hα0 _
        nlinarith
    _ = r.1 ⟨p, hp⟩ / (1 - α) := by ring

end RatioBound

/-! ### Lemma `\label{upperbound}`: upper bounds on radial derivative roots -/

section UpperBound

/-- Prefix sub-tuple of length `p ≤ n` extracted from `r : StrictOrderedPosTuple n`. -/
private def prefixPosTuple {n : ℕ} (r : StrictOrderedPosTuple n) {p : ℕ} (hp : p ≤ n) :
    PosOrderedTuple p :=
  ⟨fun i : Fin p ↦ r.1 ⟨i.val, by omega⟩,
    ⟨fun _ _ hij ↦ r.2.1.monotone (Fin.mk_le_mk.mpr hij), fun i ↦ r.2.2 ⟨i.val, by omega⟩⟩⟩

private lemma strictMono_prefixPosTuple {n : ℕ} (r : StrictOrderedPosTuple n) {p : ℕ} (hp : p ≤ n) :
    StrictMono (prefixPosTuple r hp).1 :=
  fun _ _ hij ↦ r.2.1 (Fin.mk_lt_mk.mpr hij)

/-- Splitting a sum over `Fin n` at threshold `p ≤ n` into `Fin p` plus `{l | p ≤ l.val}`. -/
private lemma sum_fin_eq_sum_prefix_add_tail {n p : ℕ} (hp : p ≤ n) (f : Fin n → ℝ) :
    (∑ l : Fin n, f l) =
      (∑ i : Fin p, f ⟨i.val, by omega⟩) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ p ≤ l.val), f l := by
  have hunion : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter fun l : Fin n ↦ l.val < p) ∪
        (Finset.univ.filter fun l : Fin n ↦ p ≤ l.val) := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun l : Fin n ↦ l.val < p)
      (Finset.univ.filter fun l : Fin n ↦ p ≤ l.val) := by
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    have h1 := (Finset.mem_filter.mp hl₁).2
    have h2 := (Finset.mem_filter.mp hl₂).2
    omega
  conv_lhs => rw [hunion, Finset.sum_union hdisj]
  congr 1
  refine (Finset.sum_bij (fun (i : Fin p) _ ↦ (⟨i.val, by omega⟩ : Fin n))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun l hl ↦ ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Comparison between the `k`-th root of `radialStepSortedRoots hm hq1` on `r` and on its
length-`p` prefix (`k < p ≤ n`). -/
private lemma radialStepSortedRoots_le_prefix {n m q : ℕ} (hm : 1 ≤ m) (hq1 : 1 ≤ q)
    (r : StrictOrderedPosTuple n) {p : ℕ} (hp : p ≤ n) (k : Fin p) :
    (radialStepSortedRoots hm hq1 (toPosOrderedTuple r)).1 ⟨k.val, by omega⟩ ≤
      (radialStepSortedRoots hm hq1 (prefixPosTuple r hp)).1 k := by
  let rFull : PosOrderedTuple n := toPosOrderedTuple r
  let rPref : PosOrderedTuple p := prefixPosTuple r hp
  let x := (radialStepSortedRoots hm hq1 rFull).1 ⟨k.val, by omega⟩
  let y := (radialStepSortedRoots hm hq1 rPref).1 k
  change x ≤ y
  obtain ⟨hx_lt, hx_gt, hx_sum⟩ :=
    radialStepSortedRoots_strict_interlace_and_eq hm hq1 (z := rFull) r.2.1 ⟨k.val, by omega⟩
  obtain ⟨hy_lt, hy_gt, hy_sum⟩ :=
    radialStepSortedRoots_strict_interlace_and_eq hm hq1 (z := rPref)
      (strictMono_prefixPosTuple r hp) k
  let a : ℝ := if hk : 0 < k.val then r.1 ⟨k.val - 1, by omega⟩ else 0
  let b : ℝ := r.1 ⟨k.val, by omega⟩
  have hx_mem : x ∈ Set.Ioo a b := by
    refine ⟨?_, hx_lt⟩
    dsimp [a]
    split_ifs with hk
    · exact hx_gt hk
    · exact radialStepSortedRoots_pos hm hq1 rFull ⟨k.val, by omega⟩
  have hy_mem : y ∈ Set.Ioo a b := by
    refine ⟨?_, hy_lt⟩
    dsimp [a]
    split_ifs with hk
    · exact hy_gt hk
    · exact radialStepSortedRoots_pos hm hq1 rPref k
  have hno_ext : ∀ s : Fin (p + 1), (extendZeroTuple rPref).1 s ∉ Set.Ioo a b := by
    intro s hs
    cases s using Fin.cases with
    | zero =>
      rw [extendZeroTuple_zero] at hs
      dsimp [a] at hs
      split_ifs at hs with hk
      · linarith [hs.1, (r.2.2 ⟨k.val - 1, by omega⟩)]
      · linarith [hs.1]
    | succ i =>
      rw [extendZeroTuple_succ] at hs
      by_cases hik : i.val < k.val
      · have hk0 : 0 < k.val := by omega
        have ha_eq : a = r.1 ⟨k.val - 1, by omega⟩ := by
          dsimp [a]; split_ifs; rfl
        have hle : rPref.1 i ≤ a := by
          rw [ha_eq]
          exact r.2.1.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith [hs.1]
      · have hge : b ≤ rPref.1 i := r.2.1.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith [hs.2]
  have hanti := strictAntiOn_weightedRootDerivSum (by omega : 0 < p + 1)
    (radialStepWeights_pos hm hq1) (extendZeroTuple rPref).1 hno_ext
  have hfy : ∑ s : Fin (p + 1),
      radialStepWeights p m q s / (y - (extendZeroTuple rPref).1 s) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [radialStepWeights_zero, radialStepWeights_succ, extendZeroTuple_zero, sub_zero,
      extendZeroTuple_succ]
    exact hy_sum
  have hfx_nonneg : 0 ≤ ∑ s : Fin (p + 1),
      radialStepWeights p m q s / (x - (extendZeroTuple rPref).1 s) := by
    have hsplit := sum_fin_eq_sum_prefix_add_tail hp (fun l : Fin n ↦ (m : ℝ) / (x - r.1 l))
    have htail_nonpos :
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ p ≤ l.val), (m : ℝ) / (x - r.1 l) ≤ 0 := by
      refine Finset.sum_nonpos fun l hl ↦ ?_
      have hk_lt : k.val < p := k.isLt
      have hpl : p ≤ l.val := (Finset.mem_filter.mp hl).2
      have hx_lt' : x < r.1 ⟨k.val, by omega⟩ := hx_lt
      have hrl : r.1 ⟨k.val, by omega⟩ ≤ r.1 l := r.2.1.monotone (Fin.mk_le_mk.mpr (by omega))
      exact div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (by linarith)
    rw [Fin.sum_univ_succ]
    simp only [radialStepWeights_zero, radialStepWeights_succ, extendZeroTuple_zero, sub_zero,
      extendZeroTuple_succ]
    change (q : ℝ) / x + ∑ j : Fin n, (m : ℝ) / (x - r.1 j) = 0 at hx_sum
    change 0 ≤ (q : ℝ) / x + ∑ i : Fin p, (m : ℝ) / (x - r.1 ⟨i.val, by omega⟩)
    linarith [hx_sum, hsplit, htail_nonpos]
  by_contra! hgt
  have hlt_val := hanti hy_mem hx_mem hgt
  linarith

/-- Comparison between the `s`-th root of `radialZeroStepSortedRoots` on `r` and on its
length-`p` prefix (`s + 1 < p ≤ n`). -/
private lemma radialZeroStepSortedRoots_le_prefix {n : ℕ} (hn : 2 ≤ n)
    (r : StrictOrderedPosTuple n) {p : ℕ} (hp2 : 2 ≤ p) (hp : p ≤ n) (s : Fin (p - 1)) :
    (radialZeroStepSortedRoots hn (toPosOrderedTuple r)).1 ⟨s.val, by omega⟩ ≤
      (radialZeroStepSortedRoots hp2 (prefixPosTuple r hp)).1 s := by
  let rFull : PosOrderedTuple n := toPosOrderedTuple r
  let rPref : PosOrderedTuple p := prefixPosTuple r hp
  let x := (radialZeroStepSortedRoots hn rFull).1 ⟨s.val, by omega⟩
  let y := (radialZeroStepSortedRoots hp2 rPref).1 s
  change x ≤ y
  obtain ⟨hx_mem, hx_sum⟩ :=
    radialZeroStepSortedRoots_strict_interlace_and_eq hn 1 (z := rFull) r.2.1 ⟨s.val, by omega⟩
  obtain ⟨hy_mem, hy_sum⟩ :=
    radialZeroStepSortedRoots_strict_interlace_and_eq hp2 1 (z := rPref)
      (strictMono_prefixPosTuple r hp) s
  have hno_pref : ∀ i : Fin p,
      rPref.1 i ∉ Set.Ioo (r.1 ⟨s.val, by omega⟩) (r.1 ⟨s.val + 1, by omega⟩) := by
    intro i hi
    by_cases his : i.val ≤ s.val
    · have hle : rPref.1 i ≤ r.1 ⟨s.val, by omega⟩ := r.2.1.monotone (Fin.mk_le_mk.mpr his)
      linarith [hi.1]
    · have hge : r.1 ⟨s.val + 1, by omega⟩ ≤ rPref.1 i :=
        r.2.1.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [hi.2]
  have hanti := strictAntiOn_weightedRootDerivSum (by omega : 0 < p)
    (fun _ : Fin p ↦ zero_lt_one) rPref.1 hno_pref
  have hfy : ∑ i : Fin p, (1 : ℝ) / (y - rPref.1 i) = 0 := by
    simp only [zero_div, zero_add, Nat.cast_one] at hy_sum
    exact hy_sum
  have hfx_nonneg : 0 ≤ ∑ i : Fin p, (1 : ℝ) / (x - rPref.1 i) := by
    simp only [zero_div, zero_add, Nat.cast_one] at hx_sum
    have hsplit := sum_fin_eq_sum_prefix_add_tail hp (fun l : Fin n ↦ (1 : ℝ) / (x - r.1 l))
    have htail_nonpos :
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ p ≤ l.val), (1 : ℝ) / (x - r.1 l) ≤ 0 := by
      refine Finset.sum_nonpos fun l hl ↦ ?_
      have hpl : p ≤ l.val := (Finset.mem_filter.mp hl).2
      have hx_lt' : x < r.1 ⟨s.val + 1, by omega⟩ := hx_mem.2
      have hrl : r.1 ⟨s.val + 1, by omega⟩ ≤ r.1 l := r.2.1.monotone (Fin.mk_le_mk.mpr (by omega))
      exact div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
    change ∑ l : Fin n, (1 : ℝ) / (x - r.1 l) = 0 at hx_sum
    change 0 ≤ ∑ i : Fin p, (1 : ℝ) / (x - r.1 ⟨i.val, by omega⟩)
    linarith [hx_sum, hsplit, htail_nonpos]
  by_contra! hgt
  have hlt_val := hanti hy_mem hx_mem hgt
  linarith

/-- Helper combining `x ≤ r` and `x ≤ c * r` into `x ≤ min 1 c * r`. -/
private lemma le_min_one_mul_of_le_of_le_mul {x c r : ℝ} (hx1 : x ≤ r) (hxc : x ≤ c * r) :
    x ≤ min 1 c * r := by
  rcases le_total 1 c with h1c | hc1
  · rw [min_eq_left h1c, one_mul]
    exact hx1
  · rw [min_eq_right hc1]
    exact hxc

/-- Lemma `\label{upperbound}` (`1 ≤ q ≤ m - 1` case): for `z_j ≤ r_j` and consecutive ratio
bound `α ∈ [0, 1)`, the `j`-th root of $S(X) = q Q(X) + m X Q'(X)$ satisfies
$s_j \le \min\bigl(1, \frac{j}{(j+1)(1-\alpha)}\bigr) r_j$ (in 1-indexed notation). -/
theorem radialStepSortedRoots_upper_bound {n m q : ℕ} (hm : 1 ≤ m)
    (hq1 : 1 ≤ q) (hqm : q ≤ m - 1) (z : PosOrderedTuple n) (r : StrictOrderedPosTuple n)
    (hzr : ∀ j : Fin n, z.1 j ≤ r.1 j) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hα : ∀ j : Fin (n - 1), r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩ ≤ α)
    (j : Fin n) :
    (radialStepSortedRoots hm hq1 z).1 j ≤
      min 1 (((j.val + 1 : ℕ) : ℝ) / (((j.val + 2 : ℕ) : ℝ) * (1 - α))) * r.1 j := by
  let rTuple : PosOrderedTuple n := toPosOrderedTuple r
  have hmono : (radialStepSortedRoots hm hq1 z).1 j ≤ (radialStepSortedRoots hm hq1 rTuple).1 j :=
    monotone_radialStepSortedRoots hm hq1 hzr j
  refine hmono.trans (le_min_one_mul_of_le_of_le_mul
    (radialStepSortedRoots_le hm hq1 rTuple j) ?_)
  have hj_lt : j.val < n := j.isLt
  let p : ℕ := j.val + 1
  have hp : p ≤ n := by omega
  let rPref : PosOrderedTuple p := prefixPosTuple r hp
  let z' : PosOrderedTuple p := radialStepSortedRoots hm hq1 rPref
  have hle_sum : (radialStepSortedRoots hm hq1 rTuple).1 j ≤ ∑ k : Fin p, z'.1 k :=
    (radialStepSortedRoots_le_prefix hm hq1 r hp ⟨j.val, by omega⟩).trans
      (Finset.single_le_sum (fun k _ ↦ (z'.2.2 k).le)
        (Finset.mem_univ (⟨j.val, by omega⟩ : Fin p)))
  have hvieta : ∑ k : Fin p, z'.1 k =
      (((q + m * (p - 1) : ℕ) : ℝ) / ((q + m * p : ℕ) : ℝ)) * ∑ i : Fin p, rPref.1 i := by
    have hsum := weightedDerivSortedRoots_sum_eq_vieta (by omega : 2 ≤ p + 1)
      (radialStepWeights p m q) (radialStepWeights_pos hm hq1) (extendZeroTuple rPref)
    have hlhs :
        ∑ s : Fin ((p + 1) - 1),
          (weightedDerivSortedRoots (by omega : 2 ≤ p + 1)
            (radialStepWeights p m q) (radialStepWeights_pos hm hq1) (extendZeroTuple rPref)).1 s =
        ∑ k : Fin p, z'.1 k :=
      Finset.sum_bij (fun (s : Fin ((p + 1) - 1)) _ ↦ (⟨s.val, by omega⟩ : Fin p))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun s _ ↦ (radialStepSortedRoots_apply hm hq1 rPref ⟨s.val, by omega⟩).symm)
    rw [hlhs, sum_radialStepWeights] at hsum
    rw [hsum, Fin.sum_univ_succ]
    simp only [radialStepWeights_zero, radialStepWeights_succ, extendZeroTuple_zero, mul_zero,
      zero_add, extendZeroTuple_succ]
    have hsum_eq :
        ∑ x : Fin p, (((q + m * p : ℕ) : ℝ) - (m : ℝ)) * rPref.1 x =
          ∑ x : Fin p, ((q + m * (p - 1) : ℕ) : ℝ) * rPref.1 x := by
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      congr 1
      have hm_eq : q + m * p = (q + m * (p - 1)) + m := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega]
        ring
      rw [hm_eq, Nat.cast_add]
      ring
    rw [hsum_eq, ← Finset.mul_sum]
    ring
  have hfrac_le :
      (((q + m * (p - 1) : ℕ) : ℝ) / ((q + m * p : ℕ) : ℝ)) ≤
        ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) := by
    have hd1 : (0 : ℝ) < ((q + m * p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd2 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hd1 hd2]
    have hnat : (q + m * (p - 1)) * (p + 1) ≤ p * (q + m * p) := by
      let p' := p - 1
      have hp_eq : p = p' + 1 := by omega
      have hqm' : q + 1 ≤ m := by omega
      change (q + m * p') * (p + 1) ≤ p * (q + m * p)
      rw [hp_eq]
      nlinarith
    exact_mod_cast hnat
  have hsum_r_le : ∑ i : Fin p, rPref.1 i ≤ r.1 j / (1 - α) :=
    sum_prefix_le_div_one_sub r hα0 hα1 hα j.isLt
  have hsum_r_nonneg : 0 ≤ ∑ i : Fin p, rPref.1 i :=
    Finset.sum_nonneg fun i _ ↦ (rPref.2.2 i).le
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  calc (radialStepSortedRoots hm hq1 rTuple).1 j
      ≤ ∑ k : Fin p, z'.1 k := hle_sum
    _ = (((q + m * (p - 1) : ℕ) : ℝ) / ((q + m * p : ℕ) : ℝ)) * ∑ i : Fin p, rPref.1 i := hvieta
    _ ≤ ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) * (r.1 j / (1 - α)) :=
        mul_le_mul hfrac_le hsum_r_le hsum_r_nonneg (by positivity)
    _ = (((j.val + 1 : ℕ) : ℝ) / (((j.val + 2 : ℕ) : ℝ) * (1 - α))) * r.1 j := by
        have hp_eq : (p : ℝ) = ((j.val + 1 : ℕ) : ℝ) := rfl
        have hp1_eq : ((p + 1 : ℕ) : ℝ) = ((j.val + 2 : ℕ) : ℝ) := by congr 1
        rw [hp_eq, hp1_eq, div_mul_div_comm, mul_div_right_comm]

/-- Specialization of `radialStepSortedRoots_upper_bound` to `α = consecutiveRatioBound r`. -/
theorem radialStepSortedRoots_upper_bound_consecutiveRatio {n m q : ℕ} (hm : 1 ≤ m)
    (hq1 : 1 ≤ q) (hqm : q ≤ m - 1) (z : PosOrderedTuple n) (r : StrictOrderedPosTuple n)
    (hzr : ∀ j : Fin n, z.1 j ≤ r.1 j) (j : Fin n) :
    (radialStepSortedRoots hm hq1 z).1 j ≤
      min 1 (((j.val + 1 : ℕ) : ℝ) /
        (((j.val + 2 : ℕ) : ℝ) * (1 - consecutiveRatioBound r))) * r.1 j :=
  radialStepSortedRoots_upper_bound hm hq1 hqm z r hzr
    (consecutiveRatioBound_nonneg r) (consecutiveRatioBound_lt_one r)
    (div_le_consecutiveRatioBound r) j

/-- Lemma `\label{upperbound}` (`q = 0` case): for `z_j ≤ r_j` and consecutive ratio bound
`α ∈ [0, 1)`, the `(j - 1)`-th root (`k = j - 2` in 0-indexed notation) of $Q'$ satisfies
$s_{j-1} \le \min\bigl(1, \frac{j}{(j+1)(1-\alpha)}\bigr) r_j$. -/
theorem radialZeroStepSortedRoots_upper_bound {n : ℕ} (hn : 2 ≤ n) (z : PosOrderedTuple n)
    (r : StrictOrderedPosTuple n) (hzr : ∀ j : Fin n, z.1 j ≤ r.1 j) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1)
    (hα : ∀ j : Fin (n - 1), r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩ ≤ α)
    (k : Fin (n - 1)) :
    (radialZeroStepSortedRoots hn z).1 k ≤
      min 1 (((k.val + 2 : ℕ) : ℝ) / (((k.val + 3 : ℕ) : ℝ) * (1 - α))) *
        r.1 ⟨k.val + 1, by omega⟩ := by
  let rTuple : PosOrderedTuple n := toPosOrderedTuple r
  have hmono : (radialZeroStepSortedRoots hn z).1 k ≤ (radialZeroStepSortedRoots hn rTuple).1 k :=
    monotone_radialZeroStepSortedRoots hn hzr k
  refine hmono.trans (le_min_one_mul_of_le_of_le_mul
    (radialZeroStepSortedRoots_mem_Icc hn rTuple k).2 ?_)
  let p : ℕ := k.val + 2
  have hp2 : 2 ≤ p := by omega
  have hp : p ≤ n := by omega
  let rPref : PosOrderedTuple p := prefixPosTuple r hp
  let z' : PosOrderedTuple (p - 1) := radialZeroStepSortedRoots hp2 rPref
  have hle_sum : (radialZeroStepSortedRoots hn rTuple).1 k ≤ ∑ s : Fin (p - 1), z'.1 s :=
    (radialZeroStepSortedRoots_le_prefix hn r hp2 hp ⟨k.val, by omega⟩).trans
      (Finset.single_le_sum (fun s _ ↦ (z'.2.2 s).le)
        (Finset.mem_univ (⟨k.val, by omega⟩ : Fin (p - 1))))
  have hvieta : ∑ s : Fin (p - 1), z'.1 s =
      (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * ∑ i : Fin p, rPref.1 i := by
    have hsum := weightedDerivSortedRoots_sum_eq_vieta hp2 (fun _ : Fin p ↦ (1 : ℝ))
      (fun _ ↦ zero_lt_one) ⟨rPref.1, rPref.2.1⟩
    have hsum_w : ∑ _j : Fin p, (1 : ℝ) = (p : ℝ) := by simp
    rw [hsum_w] at hsum
    have hsum_eq :
        ∑ l : Fin p, ((p : ℝ) - 1) * rPref.1 l =
          ∑ l : Fin p, ((p - 1 : ℕ) : ℝ) * rPref.1 l := by
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hsum_eq, ← Finset.mul_sum] at hsum
    have hlhs_eq :
        ∑ s : Fin (p - 1),
          (weightedDerivSortedRoots hp2 (fun _ : Fin p ↦ (1 : ℝ))
            (fun _ ↦ zero_lt_one) ⟨rPref.1, rPref.2.1⟩).1 s =
        ∑ s : Fin (p - 1), z'.1 s :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [← radialZeroStepSortedRoots_apply hp2 rPref s]
    rw [hlhs_eq] at hsum
    rw [hsum]
    ring
  have hfrac_le : (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ≤ ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) := by
    have hd1 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd2 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hd1 hd2]
    have hnat : (p - 1) * (p + 1) ≤ p * p := by
      have hp_eq : p = (p - 1) + 1 := by omega
      conv_rhs => rw [hp_eq]
      nlinarith
    exact_mod_cast hnat
  have hsum_r_le : ∑ i : Fin p, rPref.1 i ≤ r.1 ⟨k.val + 1, by omega⟩ / (1 - α) :=
    sum_prefix_le_div_one_sub r hα0 hα1 hα (by omega)
  have hsum_r_nonneg : 0 ≤ ∑ i : Fin p, rPref.1 i :=
    Finset.sum_nonneg fun i _ ↦ (rPref.2.2 i).le
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  calc (radialZeroStepSortedRoots hn rTuple).1 k
      ≤ ∑ s : Fin (p - 1), z'.1 s := hle_sum
    _ = (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * ∑ i : Fin p, rPref.1 i := hvieta
    _ ≤ ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) * (r.1 ⟨k.val + 1, by omega⟩ / (1 - α)) :=
        mul_le_mul hfrac_le hsum_r_le hsum_r_nonneg (by positivity)
    _ = (((k.val + 2 : ℕ) : ℝ) / (((k.val + 3 : ℕ) : ℝ) * (1 - α))) *
          r.1 ⟨k.val + 1, by omega⟩ := by
        have hp_eq : (p : ℝ) = ((k.val + 2 : ℕ) : ℝ) := rfl
        have hp1_eq : ((p + 1 : ℕ) : ℝ) = ((k.val + 3 : ℕ) : ℝ) := by congr 1
        rw [hp_eq, hp1_eq, div_mul_div_comm, mul_div_right_comm]

/-- Specialization of `radialZeroStepSortedRoots_upper_bound` to `α = consecutiveRatioBound r`. -/
theorem radialZeroStepSortedRoots_upper_bound_consecutiveRatio {n : ℕ} (hn : 2 ≤ n)
    (z : PosOrderedTuple n) (r : StrictOrderedPosTuple n) (hzr : ∀ j : Fin n, z.1 j ≤ r.1 j)
    (k : Fin (n - 1)) :
    (radialZeroStepSortedRoots hn z).1 k ≤
      min 1 (((k.val + 2 : ℕ) : ℝ) /
        (((k.val + 3 : ℕ) : ℝ) * (1 - consecutiveRatioBound r))) *
        r.1 ⟨k.val + 1, by omega⟩ :=
  radialZeroStepSortedRoots_upper_bound hn z r hzr
    (consecutiveRatioBound_nonneg r) (consecutiveRatioBound_lt_one r)
    (div_le_consecutiveRatioBound r) k

end UpperBound

/-! ### Lemma `\label{lowerbound}`: lower bounds on radial derivative roots -/

section LowerBound

/-- Negative part of the natural logarithm, $\log_-(x) = \max(0, -\log x)$. -/
def logNeg (x : ℝ) : ℝ := max 0 (-Real.log x)

/-- Definitional unfolding of `logNeg`. -/
theorem logNeg_def (x : ℝ) : logNeg x = max 0 (-Real.log x) := (rfl)

/-- `logNeg x` is nonnegative. -/
theorem logNeg_nonneg (x : ℝ) : 0 ≤ logNeg x := le_max_left 0 _

/-- Lower-bound factor
$\beta(j, \alpha) = 1 - 1 / \max(1, j - 1 - (2 + \log_-(\log(\alpha^{-1}))) / \log(\alpha^{-1}))$
from Lemma `\label{lowerbound}`. -/
def lowerBoundFactor (j : ℕ) (α : ℝ) : ℝ :=
  1 - 1 / max 1 ((j : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹)

/-- Definitional unfolding of `lowerBoundFactor`. -/
theorem lowerBoundFactor_def (j : ℕ) (α : ℝ) :
    lowerBoundFactor j α =
      1 - 1 / max 1 ((j : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) := (rfl)

/-- `lowerBoundFactor j α` is nonnegative. -/
theorem lowerBoundFactor_nonneg (j : ℕ) (α : ℝ) : 0 ≤ lowerBoundFactor j α := by
  rw [lowerBoundFactor_def]
  have h1 : (1 : ℝ) ≤ max 1 ((j : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) :=
    le_max_left 1 _
  have hdiv : 1 / max 1 ((j : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) ≤ 1 :=
    (div_le_one (by positivity)).mpr h1
  linarith

/-- `lowerBoundFactor j α` is at most `1`. -/
theorem lowerBoundFactor_le_one (j : ℕ) (α : ℝ) : lowerBoundFactor j α ≤ 1 := by
  rw [lowerBoundFactor_def]
  have hdiv : 0 ≤ 1 / max 1 ((j : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) :=
    by positivity
  linarith

/-- `lowerBoundFactor 1 α = 0` whenever `0 < α < 1`. -/
theorem lowerBoundFactor_one_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    lowerBoundFactor 1 α = 0 := by
  rw [lowerBoundFactor_def, Nat.cast_one]
  have hlog : 0 < Real.log α⁻¹ := Real.log_pos ((one_lt_inv₀ hα0).mpr hα1)
  have hneg_nonneg : 0 ≤ logNeg (Real.log α⁻¹) := logNeg_nonneg _
  have hpos : 0 < (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹ := by positivity
  have hmax : max 1 ((1 : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) = 1 :=
    max_eq_left (by linarith)
  rw [hmax, div_one, sub_self]

/-- `lowerBoundFactor j α` is nondecreasing in `j`. -/
theorem lowerBoundFactor_mono_left {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (α : ℝ) :
    lowerBoundFactor j₁ α ≤ lowerBoundFactor j₂ α := by
  rw [lowerBoundFactor_def, lowerBoundFactor_def]
  have hj_real : (j₁ : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr hj
  have hmax_le :
      max 1 ((j₁ : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) ≤
        max 1 ((j₂ : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) :=
    max_le_max_left 1 (by linarith)
  have hpos : 0 < max 1 ((j₁ : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hdiv :
      1 / max 1 ((j₂ : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) ≤
        1 / max 1 ((j₁ : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) :=
    one_div_le_one_div_of_le hpos hmax_le
  linarith

/-- Rewriting `lowerBoundFactor j (α ^ m)` with `Real.log ((α ^ m)⁻¹) = m * Real.log α⁻¹`. -/
theorem lowerBoundFactor_pow (j m : ℕ) (α : ℝ) :
    lowerBoundFactor j (α ^ m) =
      1 - 1 / max 1 ((j : ℝ) - 1 -
        (2 + logNeg ((m : ℝ) * Real.log α⁻¹)) / ((m : ℝ) * Real.log α⁻¹)) := by
  rw [lowerBoundFactor_def, ← inv_pow, Real.log_pow]

/-- Elementary inequality `2 * exp (-u) ≤ 1 - log u` for `0 < u ≤ 1`. -/
private lemma two_mul_exp_neg_le_one_sub_log {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    2 * Real.exp (-u) ≤ 1 - Real.log u := by
  let t : ℝ := (1 - u) / (1 + u)
  have hu_pos : 0 < 1 + u := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hu_pos.le
  have ht_sub : 1 - t = 2 * u / (1 + u) := by
    dsimp [t]
    field_simp [hu_pos.ne']
    ring
  have ht_sub_pos : 0 < 1 - t := by
    rw [ht_sub]
    positivity
  have hexp_neg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hexp_t : Real.exp t ≤ u⁻¹ := by
    rw [Real.exp_neg] at hexp_neg
    calc Real.exp t
        = ((Real.exp t)⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (1 - t)⁻¹ := inv_anti₀ ht_sub_pos hexp_neg
      _ = (1 + u) / (2 * u) := by rw [ht_sub, inv_div]
      _ ≤ u⁻¹ := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hu0]
          nlinarith
  have ht_le_log : t ≤ -Real.log u := by
    rw [← Real.log_inv]
    exact (Real.le_log_iff_exp_le (inv_pos.mpr hu0)).mpr hexp_t
  have hone_add_t : 1 + t = 2 / (1 + u) := by
    dsimp [t]
    field_simp [hu_pos.ne']
    ring
  have hexp_u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc 2 * Real.exp (-u)
      = 2 / Real.exp u := by rw [Real.exp_neg]; ring
    _ ≤ 2 / (1 + u) := div_le_div_of_nonneg_left (by norm_num) hu_pos hexp_u
    _ = 1 + t := hone_add_t.symm
    _ ≤ 1 - Real.log u := by linarith

/-- Telescoping harmonic-sum bound `∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / d ≤ 1 + Real.log K`
for `1 ≤ K`. -/
private lemma harmonic_sum_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    (∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h1sub : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ ≤
            Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          Real.one_sub_inv_le_log_of_pos (by positivity)
        have hident : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ =
            (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          rw [inv_div]
          field_simp [hk1_pos.ne']
          rw [Nat.cast_add, Nat.cast_one]
          ring
        linarith
      linarith [ih hk1]

/-- Geometric tail estimate
`∑ d ∈ Finset.Icc 1 N, 1 / (α⁻¹ ^ d - 1) ≤ (2 + log_-(log(α⁻¹))) / log(α⁻¹)` for `0 < α < 1` and
any `N : ℕ` (lines 659–667 of Lemma `\label{lowerbound}`). -/
private lemma sum_inv_pow_sub_one_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (α⁻¹ ^ d - 1)) ≤
      (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹ := by
  let L : ℝ := Real.log α⁻¹
  have hL_pos : 0 < L := Real.log_pos ((one_lt_inv₀ hα0).mpr hα1)
  have hexp_L : Real.exp L = α⁻¹ := Real.exp_log (inv_pos.mpr hα0)
  have hpow_exp : ∀ d : ℕ, α⁻¹ ^ d = Real.exp ((d : ℝ) * L) := fun d ↦ by
    rw [← hexp_L, ← Real.exp_nat_mul]
  have h1sub_ge : L * α ≤ 1 - α := by
    have hexp_ge : L + 1 ≤ Real.exp L := Real.add_one_le_exp L
    rw [hexp_L] at hexp_ge
    have hmul := mul_le_mul_of_nonneg_right hexp_ge hα0.le
    rw [inv_mul_cancel₀ hα0.ne'] at hmul
    linarith
  have htail_geom : ∀ M : ℕ, (∑ d ∈ Finset.Icc M N, α ^ d) ≤ α ^ M / (1 - α) := by
    intro M
    by_cases hMN : M ≤ N
    · have hbij :
          ∑ d ∈ Finset.Icc M N, α ^ d = ∑ i ∈ Finset.range (N - M + 1), α ^ (M + i) :=
        Finset.sum_bij (fun (d : ℕ) _ ↦ d - M)
          (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
          (fun d₁ hd₁ d₂ hd₂ heq ↦ by
            have := Finset.mem_Icc.mp hd₁; have := Finset.mem_Icc.mp hd₂; omega)
          (fun i hi ↦ ⟨M + i, Finset.mem_Icc.mpr
            ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
          (fun d hd ↦ by have := Finset.mem_Icc.mp hd; congr 1; omega)
      rw [hbij]
      simp_rw [pow_add]
      rw [← Finset.mul_sum, geom_sum_eq hα1.ne]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0.le M)
      have hgeom : (α ^ (N - M + 1) - 1) / (α - 1) = (1 - α ^ (N - M + 1)) / (1 - α) := by
        rw [← neg_div_neg_eq]; ring
      rw [hgeom, ← one_div, div_le_div_iff₀ (sub_pos.mpr hα1) (sub_pos.mpr hα1)]
      have : 0 ≤ α ^ (N - M + 1) := pow_nonneg hα0.le _
      nlinarith
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact div_nonneg (pow_nonneg hα0.le M) (sub_pos.mpr hα1).le
  have hterm_exp : ∀ {d : ℕ}, 1 ≤ (d : ℝ) * L → (1 : ℝ) / (α⁻¹ ^ d - 1) ≤ 2 * α ^ d := by
    intro d hy_ge1
    have hexp_ge2 : 2 ≤ Real.exp ((d : ℝ) * L) := by
      linarith [Real.add_one_le_exp ((d : ℝ) * L)]
    rw [hpow_exp d, div_le_iff₀ (by linarith)]
    have hmul_exp : Real.exp ((d : ℝ) * L) * α ^ d = 1 := by
      rw [← hpow_exp d, inv_pow, inv_mul_cancel₀ (pow_ne_zero d hα0.ne')]
    nlinarith
  by_cases hL1 : 1 ≤ L
  · have hlogNeg0 : logNeg L = 0 := by
      rw [logNeg_def, max_eq_left]; linarith [Real.log_nonneg hL1]
    rw [hlogNeg0, add_zero]
    calc ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (α⁻¹ ^ d - 1)
        ≤ ∑ d ∈ Finset.Icc 1 N, 2 * α ^ d := Finset.sum_le_sum fun d hd ↦ hterm_exp (by
            have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hd).1; nlinarith)
      _ = 2 * ∑ d ∈ Finset.Icc 1 N, α ^ d := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (α ^ 1 / (1 - α)) := mul_le_mul_of_nonneg_left (htail_geom 1) (by norm_num)
      _ ≤ 2 / L := by
          rw [pow_one, ← mul_div_assoc, div_le_div_iff₀ (sub_pos.mpr hα1) hL_pos]; nlinarith
  · push Not at hL1
    have hlogNeg_eq : logNeg L = -Real.log L := by
      rw [logNeg_def, max_eq_right]; linarith [Real.log_neg hL_pos hL1]
    rw [hlogNeg_eq]
    let K : ℕ := Nat.floor (1 / L)
    have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast ((one_lt_div hL_pos).mpr hL1).le)
    have hKL_le1 : (K : ℝ) * L ≤ 1 := (le_div_iff₀ hL_pos).mp (Nat.floor_le (by positivity))
    have h1_lt_K1L : 1 < ((K : ℝ) + 1) * L :=
      (div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one (1 / L))
    have hsplit :
        ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (α⁻¹ ^ d - 1) =
          (∑ d ∈ Finset.Icc 1 (min K N), (1 : ℝ) / (α⁻¹ ^ d - 1)) +
            ∑ d ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (α⁻¹ ^ d - 1) := by
      have hunion : Finset.Icc 1 N = Finset.Icc 1 (min K N) ∪ Finset.Icc (K + 1) N := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (min K N)) (Finset.Icc (K + 1) N) := by
        rw [Finset.disjoint_left]; intro d hd1 hd2
        have := (Finset.mem_Icc.mp hd1).2; have := (Finset.mem_Icc.mp hd2).1; omega
      rw [hunion, Finset.sum_union hdisj]
    have hpart1 :
        (∑ d ∈ Finset.Icc 1 (min K N), (1 : ℝ) / (α⁻¹ ^ d - 1)) ≤
          (1 + Real.log (K : ℝ)) / L := by
      have h1 :
          (∑ d ∈ Finset.Icc 1 (min K N), (1 : ℝ) / (α⁻¹ ^ d - 1)) ≤
            ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / ((d : ℝ) * L) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.min_le_left K N)) fun d hd _ ↦ ?_).trans
          (Finset.sum_le_sum fun d hd ↦ ?_)
        · rw [hpow_exp d]
          have hy_pos : 0 < (d : ℝ) * L :=
            mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1) hL_pos
          have : 1 < Real.exp ((d : ℝ) * L) := Real.one_lt_exp_iff.mpr hy_pos
          exact div_nonneg zero_le_one (by linarith)
        · rw [hpow_exp d]
          have hy_pos : 0 < (d : ℝ) * L :=
            mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1) hL_pos
          exact one_div_le_one_div_of_le hy_pos (by linarith [Real.add_one_le_exp ((d : ℝ) * L)])
      have h2 : ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / ((d : ℝ) * L) =
          (∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ)) / L := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun d _ ↦ by ring
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (harmonic_sum_le_one_add_log hK1) hL_pos.le)
    have hpart2 :
        (∑ d ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (α⁻¹ ^ d - 1)) ≤
          2 * Real.exp (-((K : ℝ) * L)) / L := by
      have hαK_eq : α ^ K = Real.exp (-((K : ℝ) * L)) := by
        rw [Real.exp_neg, ← hpow_exp K, inv_pow, inv_inv]
      calc ∑ d ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (α⁻¹ ^ d - 1)
          ≤ ∑ d ∈ Finset.Icc (K + 1) N, 2 * α ^ d := Finset.sum_le_sum fun d hd ↦ hterm_exp (by
              have : ((K : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
              nlinarith)
        _ = 2 * ∑ d ∈ Finset.Icc (K + 1) N, α ^ d := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (α ^ (K + 1) / (1 - α)) :=
            mul_le_mul_of_nonneg_left (htail_geom (K + 1)) (by norm_num)
        _ ≤ 2 * α ^ K / L := by
            rw [pow_succ, ← mul_div_assoc, div_le_div_iff₀ (sub_pos.mpr hα1) hL_pos]
            have : 0 ≤ α ^ K := pow_nonneg hα0.le K; nlinarith
        _ = 2 * Real.exp (-((K : ℝ) * L)) / L := by rw [hαK_eq]
    have hu_pos : 0 < (K : ℝ) * L := mul_pos (Nat.cast_pos.mpr hK1) hL_pos
    have hlog_u : Real.log ((K : ℝ) * L) = Real.log (K : ℝ) + Real.log L :=
      Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) hL_pos.ne'
    have hbound_u := two_mul_exp_neg_le_one_sub_log hu_pos hKL_le1
    rw [hsplit]
    calc (∑ d ∈ Finset.Icc 1 (min K N), (1 : ℝ) / (α⁻¹ ^ d - 1)) +
            ∑ d ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (α⁻¹ ^ d - 1)
        ≤ (1 + Real.log (K : ℝ)) / L + 2 * Real.exp (-((K : ℝ) * L)) / L :=
          add_le_add hpart1 hpart2
      _ = (1 + Real.log (K : ℝ) + 2 * Real.exp (-((K : ℝ) * L))) / L := by ring
      _ ≤ (2 + -Real.log L) / L := div_le_div_of_nonneg_right (by linarith) hL_pos.le

/-- Core partial-fraction lower bound shared by `q ≥ 1` and `q = 0`: if `x ∈ (r_{j-1}, r_j)`
(`1 ≤ j < n`) satisfies `∑ l : Fin n, 1 / (x - r_l) ≤ 0`, then
`lowerBoundFactor (j + 1) α * r_j ≤ x`. -/
private lemma lowerBoundFactor_mul_le_of_sum_nonpos {n : ℕ} (r : StrictOrderedPosTuple n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hα : ∀ i : Fin (n - 1), r.1 ⟨i.val, by omega⟩ / r.1 ⟨i.val + 1, by omega⟩ ≤ α)
    (j : Fin n) (hj : 1 ≤ j.val) {x : ℝ}
    (hx_gt : r.1 ⟨j.val - 1, by omega⟩ < x) (hx_lt : x < r.1 j)
    (hsum : ∑ l : Fin n, (1 : ℝ) / (x - r.1 l) ≤ 0) :
    lowerBoundFactor (j.val + 1) α * r.1 j ≤ x := by
  have hrj_pos : 0 < r.1 j := r.2.2 j
  have hsplit_all :
      (∑ l : Fin n, (1 : ℝ) / (x - r.1 l)) =
        (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < j.val), (1 : ℝ) / (x - r.1 l)) +
          (1 : ℝ) / (x - r.1 j) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ j.val < l.val), (1 : ℝ) / (x - r.1 l) := by
    have hunion : (Finset.univ : Finset (Fin n)) =
        insert j ((Finset.univ.filter fun l : Fin n ↦ l.val < j.val) ∪
          (Finset.univ.filter fun l : Fin n ↦ j.val < l.val)) := by
      ext l; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff, Fin.ext_iff]; omega
    have hdisj : Disjoint (Finset.univ.filter fun l : Fin n ↦ l.val < j.val)
        (Finset.univ.filter fun l : Fin n ↦ j.val < l.val) := by
      rw [Finset.disjoint_left]; intro l hl1 hl2
      have := (Finset.mem_filter.mp hl1).2; have := (Finset.mem_filter.mp hl2).2; omega
    conv_lhs => rw [hunion, Finset.sum_insert (by simp), Finset.sum_union hdisj]
    ring
  have hlower_ge :
      (j.val : ℝ) / r.1 j ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < j.val), (1 : ℝ) / (x - r.1 l) := by
    have hcard : (Finset.univ.filter (fun l : Fin n ↦ l.val < j.val)).card = j.val := by
      have hbij : (Finset.univ.filter (fun l : Fin n ↦ l.val < j.val)).card =
          (Finset.range j.val).card :=
        Finset.card_bij (fun (l : Fin n) _ ↦ l.val)
          (fun _ hl ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hl).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun i hi ↦ ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    calc (j.val : ℝ) / r.1 j
        = ∑ _l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < j.val), (1 : ℝ) / r.1 j := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
      _ ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < j.val), (1 : ℝ) / (x - r.1 l) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hlj : l.val < j.val := (Finset.mem_filter.mp hl).2
          have hrl : r.1 l ≤ r.1 ⟨j.val - 1, by omega⟩ :=
            r.2.1.monotone (Fin.mk_le_mk.mpr (by omega))
          exact one_div_le_one_div_of_le (by linarith) (by linarith [(r.2.2 l)])
  have hupper_ge :
      -((2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) / r.1 j ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ j.val < l.val), (1 : ℝ) / (x - r.1 l) := by
    have h1 :
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ j.val < l.val),
            -((1 : ℝ) / (α⁻¹ ^ (l.val - j.val) - 1)) / r.1 j ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ j.val < l.val), (1 : ℝ) / (x - r.1 l) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hjl : j.val < l.val := (Finset.mem_filter.mp hl).2
      have hgeom : r.1 j ≤ α ^ (l.val - j.val) * r.1 l :=
        le_pow_mul_of_ratio_le r hα0.le hα (by omega) l.isLt
      have hinv_pow : α⁻¹ ^ (l.val - j.val) * r.1 j ≤ r.1 l := by
        rw [inv_pow]; have hp : 0 < α ^ (l.val - j.val) := pow_pos hα0 _
        calc (α ^ (l.val - j.val))⁻¹ * r.1 j
            ≤ (α ^ (l.val - j.val))⁻¹ * (α ^ (l.val - j.val) * r.1 l) :=
              mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr hp.le)
          _ = r.1 l := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      have hpow_gt1 : 1 < α⁻¹ ^ (l.val - j.val) :=
        one_lt_pow₀ ((one_lt_inv₀ hα0).mpr hα1) (by omega)
      have hden_pos : 0 < (α⁻¹ ^ (l.val - j.val) - 1) * r.1 j := mul_pos (by linarith) hrj_pos
      have hdiff_ge : (α⁻¹ ^ (l.val - j.val) - 1) * r.1 j ≤ r.1 l - x := by
        calc (α⁻¹ ^ (l.val - j.val) - 1) * r.1 j
            = α⁻¹ ^ (l.val - j.val) * r.1 j - r.1 j := by ring
          _ ≤ r.1 l - x := by linarith
      have hdiv_pos_le := one_div_le_one_div_of_le hden_pos hdiff_ge
      have hneg_eq1 :
          -((1 : ℝ) / (α⁻¹ ^ (l.val - j.val) - 1)) / r.1 j =
            -((1 : ℝ) / ((α⁻¹ ^ (l.val - j.val) - 1) * r.1 j)) := by field_simp [hden_pos.ne']
      have hneg_eq2 : (1 : ℝ) / (x - r.1 l) = -((1 : ℝ) / (r.1 l - x)) := by
        have hrl_gt : r.1 j < r.1 l := r.2.1 (show j < l from hjl)
        have hx_ne : x - r.1 l ≠ 0 := by linarith
        have hrx_ne : r.1 l - x ≠ 0 := by linarith
        field_simp [hx_ne, hrx_ne]; ring
      linarith
    have hreindex :
        (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ j.val < l.val),
          -((1 : ℝ) / (α⁻¹ ^ (l.val - j.val) - 1)) / r.1 j) =
        -(∑ d ∈ Finset.Icc 1 (n - 1 - j.val), (1 : ℝ) / (α⁻¹ ^ d - 1)) / r.1 j := by
      rw [← Finset.sum_div, ← Finset.sum_neg_distrib]; congr 1
      refine Finset.sum_bij (fun (l : Fin n) _ ↦ l.val - j.val)
        (fun l hl ↦ Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_filter.mp hl).2; omega, by have := l.isLt; omega⟩)
        (fun l₁ hl₁ l₂ hl₂ heq ↦ by
          have := (Finset.mem_filter.mp hl₁).2; have := (Finset.mem_filter.mp hl₂).2
          exact Fin.ext (by omega))
        (fun d hd ↦ by
          have := Finset.mem_Icc.mp hd
          exact ⟨⟨j.val + d, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    calc -((2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) / r.1 j
        ≤ -(∑ d ∈ Finset.Icc 1 (n - 1 - j.val), (1 : ℝ) / (α⁻¹ ^ d - 1)) / r.1 j :=
          div_le_div_of_nonneg_right
            (neg_le_neg (sum_inv_pow_sub_one_le hα0 hα1 (n - 1 - j.val))) hrj_pos.le
      _ = ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ j.val < l.val),
            -((1 : ℝ) / (α⁻¹ ^ (l.val - j.val) - 1)) / r.1 j := hreindex.symm
      _ ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ j.val < l.val), (1 : ℝ) / (x - r.1 l) := h1
  have hcomb :
      ((j.val : ℝ) - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) / r.1 j +
        (1 : ℝ) / (x - r.1 j) ≤ 0 := by
    have hring :
        ((j.val : ℝ) - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) / r.1 j =
          (j.val : ℝ) / r.1 j + (-((2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) / r.1 j) := by ring
    linarith [hsum, hsplit_all, hlower_ge, hupper_ge, hring]
  have hmul_r := mul_nonpos_of_nonneg_of_nonpos hrj_pos.le hcomb
  rw [mul_add, mul_div_cancel₀ _ hrj_pos.ne'] at hmul_r
  have h1_sub_pos : 0 < 1 - x / r.1 j := by rw [sub_pos, div_lt_one hrj_pos]; exact hx_lt
  have hterm_x : r.1 j * ((1 : ℝ) / (x - r.1 j)) = -(1 / (1 - x / r.1 j)) := by
    have hx_ne : x - r.1 j ≠ 0 := by linarith
    field_simp [hrj_pos.ne', hx_ne]; ring
  rw [hterm_x] at hmul_r
  have hA_le :
      ((j.val + 1 : ℕ) : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹ ≤
        1 / (1 - x / r.1 j) := by rw [Nat.cast_add, Nat.cast_one]; linarith
  have h1_le : 1 ≤ 1 / (1 - x / r.1 j) := by
    rw [one_le_div h1_sub_pos]
    have : 0 < x / r.1 j := div_pos (lt_trans (r.2.2 ⟨j.val - 1, by omega⟩) hx_gt) hrj_pos
    linarith
  have hmax_pos :
      0 < max 1 (((j.val + 1 : ℕ) : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hinv_le : 1 - x / r.1 j ≤
      1 / max 1 (((j.val + 1 : ℕ) : ℝ) - 1 - (2 + logNeg (Real.log α⁻¹)) / Real.log α⁻¹) := by
    rw [le_div_iff₀ hmax_pos, mul_comm, ← le_div_iff₀ h1_sub_pos]
    exact max_le h1_le hA_le
  rw [lowerBoundFactor_def]; exact (le_div_iff₀ hrj_pos).mp (by linarith)

/-- Lemma `\label{lowerbound}` (`1 ≤ q` case, holding for all `1 ≤ q` and in particular
`1 ≤ q ≤ m - 1`): for `r_j ≤ z_j` and consecutive ratio bound `α ∈ (0, 1)`, the `j`-th root of
$S(X) = q Q(X) + m X Q'(X)$ satisfies $s_j \ge \beta(j, \alpha) r_j$ (in 1-indexed notation). -/
theorem radialStepSortedRoots_lower_bound {n m q : ℕ} (hm : 1 ≤ m)
    (hq1 : 1 ≤ q) (z : PosOrderedTuple n) (r : StrictOrderedPosTuple n)
    (hrz : ∀ j : Fin n, r.1 j ≤ z.1 j) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hα : ∀ j : Fin (n - 1), r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩ ≤ α)
    (j : Fin n) :
    lowerBoundFactor (j.val + 1) α * r.1 j ≤ (radialStepSortedRoots hm hq1 z).1 j := by
  rcases eq_or_ne j.val 0 with hj0 | hj_ne0
  · rw [show j.val + 1 = 1 by omega, lowerBoundFactor_one_of_pos hα0 hα1, zero_mul]
    exact (radialStepSortedRoots_pos hm hq1 z j).le
  · have hj1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj_ne0
    let rTuple : PosOrderedTuple n := toPosOrderedTuple r
    refine le_trans ?_ (monotone_radialStepSortedRoots hm hq1 (show rTuple ≤ z from hrz) j)
    let x := (radialStepSortedRoots hm hq1 rTuple).1 j
    obtain ⟨hx_lt, hx_gt, hx_sum⟩ :=
      radialStepSortedRoots_strict_interlace_and_eq hm hq1 (z := rTuple) r.2.1 j
    change (q : ℝ) / x + ∑ l : Fin n, (m : ℝ) / (x - r.1 l) = 0 at hx_sum
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hx_pos : 0 < x := radialStepSortedRoots_pos hm hq1 rTuple j
    have hsum_nonpos : ∑ l : Fin n, (1 : ℝ) / (x - r.1 l) ≤ 0 := by
      have hq_div : 0 ≤ (q : ℝ) / x := div_nonneg hq_nonneg hx_pos.le
      have hmul : (m : ℝ) * ∑ l : Fin n, (1 : ℝ) / (x - r.1 l) =
          ∑ l : Fin n, (m : ℝ) / (x - r.1 l) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hnonpos_m : (m : ℝ) * ∑ l : Fin n, (1 : ℝ) / (x - r.1 l) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right hnonpos_m hm_pos
    exact lowerBoundFactor_mul_le_of_sum_nonpos r hα0 hα1 hα j hj1 (hx_gt hj1) hx_lt hsum_nonpos

/-- Specialization of `radialStepSortedRoots_lower_bound` to `α = consecutiveRatioBound r`
when `2 ≤ n`. -/
theorem radialStepSortedRoots_lower_bound_consecutiveRatio {n m q : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hq1 : 1 ≤ q) (z : PosOrderedTuple n) (r : StrictOrderedPosTuple n)
    (hrz : ∀ j : Fin n, r.1 j ≤ z.1 j) (j : Fin n) :
    lowerBoundFactor (j.val + 1) (consecutiveRatioBound r) * r.1 j ≤
      (radialStepSortedRoots hm hq1 z).1 j :=
  radialStepSortedRoots_lower_bound hm hq1 z r hrz
    (consecutiveRatioBound_pos hn r) (consecutiveRatioBound_lt_one r)
    (div_le_consecutiveRatioBound r) j

/-- Lemma `\label{lowerbound}` (`q = 0` case): for `r_j ≤ z_j` and consecutive ratio bound
`α ∈ (0, 1)`, the `(j - 1)`-th root (`k = j - 2` in 0-indexed notation) of $Q'$ satisfies
$s_{j-1} \ge \beta(j, \alpha) r_j$. -/
theorem radialZeroStepSortedRoots_lower_bound {n : ℕ} (hn : 2 ≤ n) (z : PosOrderedTuple n)
    (r : StrictOrderedPosTuple n) (hrz : ∀ j : Fin n, r.1 j ≤ z.1 j) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1)
    (hα : ∀ j : Fin (n - 1), r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩ ≤ α)
    (k : Fin (n - 1)) :
    lowerBoundFactor (k.val + 2) α * r.1 ⟨k.val + 1, by omega⟩ ≤
      (radialZeroStepSortedRoots hn z).1 k := by
  let rTuple : PosOrderedTuple n := toPosOrderedTuple r
  refine le_trans ?_ (monotone_radialZeroStepSortedRoots hn (show rTuple ≤ z from hrz) k)
  let x := (radialZeroStepSortedRoots hn rTuple).1 k
  obtain ⟨hx_mem, hx_sum⟩ :=
    radialZeroStepSortedRoots_strict_interlace_and_eq hn 1 (z := rTuple) r.2.1 k
  simp only [zero_div, zero_add, Nat.cast_one] at hx_sum
  let jIdx : Fin n := ⟨k.val + 1, by omega⟩
  have hj1 : 1 ≤ jIdx.val := by dsimp [jIdx]; omega
  have hj_prev : (⟨jIdx.val - 1, by omega⟩ : Fin n) = ⟨k.val, by omega⟩ := by ext; dsimp [jIdx]
  have hx_gt : r.1 ⟨jIdx.val - 1, by omega⟩ < x := by rw [hj_prev]; exact hx_mem.1
  have hres := lowerBoundFactor_mul_le_of_sum_nonpos r hα0 hα1 hα jIdx hj1 hx_gt hx_mem.2
    (le_of_eq hx_sum)
  have hidx_eq : jIdx.val + 1 = k.val + 2 := by dsimp [jIdx]
  rwa [hidx_eq] at hres

/-- Specialization of `radialZeroStepSortedRoots_lower_bound` to `α = consecutiveRatioBound r`. -/
theorem radialZeroStepSortedRoots_lower_bound_consecutiveRatio {n : ℕ} (hn : 2 ≤ n)
    (z : PosOrderedTuple n) (r : StrictOrderedPosTuple n) (hrz : ∀ j : Fin n, r.1 j ≤ z.1 j)
    (k : Fin (n - 1)) :
    lowerBoundFactor (k.val + 2) (consecutiveRatioBound r) * r.1 ⟨k.val + 1, by omega⟩ ≤
      (radialZeroStepSortedRoots hn z).1 k :=
  radialZeroStepSortedRoots_lower_bound hn z r hrz
    (consecutiveRatioBound_pos hn r) (consecutiveRatioBound_lt_one r)
    (div_le_consecutiveRatioBound r) k

end LowerBound

/-! ### Lemma `\label{boundsmderivations}`: $m$-th derivative factorization and radius bounds -/

section BoundsMDerivations

/-- Raise every entry of `r : PosOrderedTuple n` to the `m`-th power. -/
def posTuplePow {n : ℕ} (r : PosOrderedTuple n) (m : ℕ) : PosOrderedTuple n :=
  ⟨fun j : Fin n ↦ r.1 j ^ m,
    ⟨fun i _ hij ↦ pow_le_pow_left₀ (r.2.2 i).le (r.2.1 hij) m,
     fun j ↦ pow_pos (r.2.2 j) m⟩⟩

/-- Componentwise evaluation of `posTuplePow`. -/
@[simp, grind =]
theorem posTuplePow_apply {n : ℕ} (r : PosOrderedTuple n) (m : ℕ) (j : Fin n) :
    (posTuplePow r m).1 j = r.1 j ^ m := (rfl)

/-- Raise every entry of `r : StrictOrderedPosTuple n` to the `m`-th power (`1 ≤ m`). -/
private def strictPosTuplePow {n : ℕ} (r : StrictOrderedPosTuple n) (m : ℕ) (hm : 1 ≤ m) :
    StrictOrderedPosTuple n :=
  ⟨fun j : Fin n ↦ r.1 j ^ m,
    ⟨fun i _ hij ↦ pow_lt_pow_left₀ (r.2.1 hij) (r.2.2 i).le (by omega),
     fun j ↦ pow_pos (r.2.2 j) m⟩⟩

private lemma strictPosTuplePow_ratio_le {n m : ℕ} (hm : 1 ≤ m) (r : StrictOrderedPosTuple n)
    {α : ℝ} (hα : ∀ j : Fin (n - 1), r.1 ⟨j.val, by omega⟩ / r.1 ⟨j.val + 1, by omega⟩ ≤ α)
    (i : Fin (n - 1)) :
    (strictPosTuplePow r m hm).1 ⟨i.val, by omega⟩ /
      (strictPosTuplePow r m hm).1 ⟨i.val + 1, by omega⟩ ≤ α ^ m := by
  dsimp [strictPosTuplePow]
  rw [← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (r.2.2 _).le (r.2.2 _).le) (hα i) m

/-- Positive radial root tuple $(R_j^{(n)})_{1 \le j \le n-1}$ of the $m$-th derivative
$P_{n,m}^{(m)}(z) = \frac{(nm)!}{((n-1)m)!} \prod_{j=1}^{n-1} (z^m - (R_j^{(n)})^m)$
from Lemma `\label{boundsmderivations}`. -/
def mthDerivRadialRadii {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (r : PosOrderedTuple n) :
    PosOrderedTuple (n - 1) :=
  ⟨fun j : Fin (n - 1) ↦
      ((iteratedRadialSortedRoots hn hm (posTuplePow r m) m hm le_rfl).1 j) ^
        ((1 : ℝ) / (m : ℝ)),
    ⟨fun i _ hij ↦ Real.rpow_le_rpow
        ((iteratedRadialSortedRoots hn hm (posTuplePow r m) m hm le_rfl).2.2 i).le
        ((iteratedRadialSortedRoots hn hm (posTuplePow r m) m hm le_rfl).2.1 hij)
        (by positivity),
     fun j ↦ Real.rpow_pos_of_pos
        ((iteratedRadialSortedRoots hn hm (posTuplePow r m) m hm le_rfl).2.2 j) _⟩⟩

/-- Componentwise evaluation of `mthDerivRadialRadii`. -/
@[simp, grind =]
theorem mthDerivRadialRadii_apply {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (r : PosOrderedTuple n)
    (j : Fin (n - 1)) :
    (mthDerivRadialRadii hn hm r).1 j =
      ((iteratedRadialSortedRoots hn hm (posTuplePow r m) m hm le_rfl).1 j) ^
        ((1 : ℝ) / (m : ℝ)) := (rfl)

/-- Raising `(mthDerivRadialRadii hn hm r).1 j` to the `m`-th power recovers the `j`-th root of
$Q_m$. -/
theorem mthDerivRadialRadii_pow_m {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (r : PosOrderedTuple n)
    (j : Fin (n - 1)) :
    ((mthDerivRadialRadii hn hm r).1 j) ^ m =
      (iteratedRadialSortedRoots hn hm (posTuplePow r m) m hm le_rfl).1 j := by
  let y := (iteratedRadialSortedRoots hn hm (posTuplePow r m) m hm le_rfl).1 j
  have hy_pos : 0 < y :=
    (iteratedRadialSortedRoots hn hm (posTuplePow r m) m hm le_rfl).2.2 j
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mthDerivRadialRadii_apply]
  change (y ^ ((1 : ℝ) / (m : ℝ))) ^ m = y
  rw [← Real.rpow_natCast (y ^ ((1 : ℝ) / (m : ℝ))) m, ← Real.rpow_mul hy_pos.le,
    one_div_mul_cancel hm_ne, Real.rpow_one]

/-- Lemma `\label{boundsmderivations}` (factorization identity):
$(d/dz)^m P_{n,m}(z) = \frac{(nm)!}{((n-1)m)!} \prod_{j=1}^{n-1} (z^m - (R_j^{(n)})^m)$
over $\mathbb{C}[X]$. -/
theorem derivative_m_radialPoly_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (r : PosOrderedTuple n) :
    (derivative^[m]) (radialPoly n m r.1) =
      C ((Nat.factorial (n * m) / Nat.factorial ((n - 1) * m) : ℕ) : ℂ) *
        radialPoly (n - 1) m (mthDerivRadialRadii hn hm r).1 := by
  let Q₀ : ℝ[X] := ∏ j : Fin n, (X - C ((posTuplePow r m).1 j))
  have hP0 : radialPoly n m r.1 = (Q₀.map (algebraMap ℝ ℂ)).comp (X ^ m) := by
    rw [radialPoly_eq_map_comp_X_pow n m r.1]
    rfl
  rw [hP0, iterated_derivative_map_comp_X_pow hm hm le_rfl Q₀, Nat.sub_self, pow_zero, one_mul,
    iteratedRadialPoly_m_eq_prod hn hm (posTuplePow r m)]
  simp only [Polynomial.map_mul, Polynomial.map_C, mul_comp, C_comp, Polynomial.map_prod,
    Polynomial.map_sub, map_X, prod_comp, sub_comp, X_comp]
  congr 1
  rw [radialPoly_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpow :
      algebraMap ℝ ℂ ((iteratedRadialSortedRoots hn hm (posTuplePow r m) m hm le_rfl).1 i) =
        ((mthDerivRadialRadii hn hm r).1 i : ℂ) ^ m := by
    rw [← mthDerivRadialRadii_pow_m hn hm r i, map_pow]
    rfl
  rw [hpow]

/-- Real-coefficient counterpart of `derivative_m_radialPoly_eq` for `radialPolyReal`. -/
theorem derivative_m_radialPolyReal_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (r : PosOrderedTuple n) :
    (derivative^[m]) (radialPolyReal n m r.1) =
      C ((Nat.factorial (n * m) / Nat.factorial ((n - 1) * m) : ℕ) : ℝ) *
        radialPolyReal (n - 1) m (mthDerivRadialRadii hn hm r).1 := by
  let Q₀ : ℝ[X] := ∏ j : Fin n, (X - C ((posTuplePow r m).1 j))
  have hP0 : radialPolyReal n m r.1 = Q₀.comp (X ^ m) := by
    rw [radialPolyReal_eq_comp_X_pow n m r.1]
    rfl
  rw [hP0, iterated_derivative_comp_X_pow hm hm le_rfl Q₀, Nat.sub_self, pow_zero, one_mul,
    iteratedRadialPoly_m_eq_prod hn hm (posTuplePow r m)]
  simp only [mul_comp, C_comp, prod_comp, sub_comp, X_comp]
  congr 1
  rw [radialPolyReal_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← mthDerivRadialRadii_pow_m hn hm r i]

/-- Lemma `\label{boundsmderivations}` (upper bound): if $r_j^{(n)} \le r_j$ for all
$1 \le j \le n$, then for all $1 \le j \le n - 1$,
$$R_j^{(n)} \le \min\left(1, \frac{j + 1}{(j + 2)(1 - \alpha^m)}\right) r_{j+1}.$$ -/
theorem mthDerivRadialRadii_upper_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (r : PosOrderedTuple n) (rUpper : StrictOrderedPosTuple n)
    (hr : ∀ j : Fin n, r.1 j ≤ rUpper.1 j) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hα : ∀ j : Fin (n - 1),
      rUpper.1 ⟨j.val, by omega⟩ / rUpper.1 ⟨j.val + 1, by omega⟩ ≤ α)
    (j : Fin (n - 1)) :
    (mthDerivRadialRadii hn hm r).1 j ≤
      min 1 (((j.val + 2 : ℕ) : ℝ) / (((j.val + 3 : ℕ) : ℝ) * (1 - α ^ m))) *
        rUpper.1 ⟨j.val + 1, by omega⟩ := by
  let RUp : StrictOrderedPosTuple n := strictPosTuplePow rUpper m hm
  have hαm0 : 0 ≤ α ^ m := pow_nonneg hα0 m
  have hαm1 : α ^ m < 1 := pow_lt_one₀ hα0 hα1 (by omega)
  have h1αm : 0 < 1 - α ^ m := sub_pos.mpr hαm1
  have hRUp_ratio : ∀ i : Fin (n - 1),
      RUp.1 ⟨i.val, by omega⟩ / RUp.1 ⟨i.val + 1, by omega⟩ ≤ α ^ m :=
    strictPosTuplePow_ratio_le hm rUpper hα
  let c₁ : ℕ → ℝ := fun s ↦ min 1 (((s + 2 : ℕ) : ℝ) / (((s + 3 : ℕ) : ℝ) * (1 - α ^ m)))
  let c₀ : ℕ → ℝ := fun s ↦ min 1 (((s + 1 : ℕ) : ℝ) / (((s + 2 : ℕ) : ℝ) * (1 - α ^ m)))
  have hc₁_pos : ∀ s : ℕ, 0 < c₁ s := fun s ↦ lt_min zero_lt_one (by positivity)
  have hc₀_pos : ∀ s : ℕ, 0 < c₀ s := fun s ↦ lt_min zero_lt_one (by positivity)
  have hc₀_le_c₁ : ∀ s : ℕ, c₀ s ≤ c₁ s := fun s ↦ by
    refine min_le_min le_rfl ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hreal : ((s + 1 : ℕ) : ℝ) * ((s + 3 : ℕ) : ℝ) ≤
        ((s + 2 : ℕ) : ℝ) * ((s + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show (s + 1) * (s + 3) ≤ (s + 2) * (s + 2) by nlinarith)
    nlinarith
  have hc₁_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → c₁ s₁ ≤ c₁ s₂ := fun {s₁ s₂} hs ↦ by
    refine min_le_min le_rfl ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hreal : ((s₁ + 2 : ℕ) : ℝ) * ((s₂ + 3 : ℕ) : ℝ) ≤
        ((s₂ + 2 : ℕ) : ℝ) * ((s₁ + 3 : ℕ) : ℝ) := by
      exact_mod_cast (show (s₁ + 2) * (s₂ + 3) ≤ (s₂ + 2) * (s₁ + 3) by nlinarith)
    nlinarith
  have hc₀_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → c₀ s₁ ≤ c₀ s₂ := fun {s₁ s₂} hs ↦ by
    refine min_le_min le_rfl ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hreal : ((s₁ + 1 : ℕ) : ℝ) * ((s₂ + 2 : ℕ) : ℝ) ≤
        ((s₂ + 1 : ℕ) : ℝ) * ((s₁ + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show (s₁ + 1) * (s₂ + 2) ≤ (s₂ + 1) * (s₁ + 2) by nlinarith)
    nlinarith
  let U : ℕ → StrictOrderedPosTuple (n - 1) := fun k ↦
    ⟨fun s : Fin (n - 1) ↦ c₁ s.val * (c₀ s.val) ^ (k - 1) * RUp.1 ⟨s.val + 1, by omega⟩,
      ⟨fun s₁ s₂ hs ↦ mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
          (mul_le_mul (hc₁_mono hs.le)
            (pow_le_pow_left₀ (hc₀_pos _).le (hc₀_mono hs.le) _)
            (pow_nonneg (hc₀_pos _).le _) (hc₁_pos _).le)
          (RUp.2.1 (Fin.mk_lt_mk.mpr (by omega)))
          (RUp.2.2 _).le (mul_pos (hc₁_pos _) (pow_pos (hc₀_pos _) _)),
       fun s ↦ mul_pos (mul_pos (hc₁_pos _) (pow_pos (hc₀_pos _) _)) (RUp.2.2 _)⟩⟩
  have hU_ratio : ∀ (k : ℕ) (i : Fin ((n - 1) - 1)),
      (U k).1 ⟨i.val, by omega⟩ / (U k).1 ⟨i.val + 1, by omega⟩ ≤ α ^ m := by
    intro k i
    rw [div_le_iff₀ ((U k).2.2 _)]
    dsimp [U]
    have h3 : RUp.1 ⟨i.val + 1, by omega⟩ ≤ α ^ m * RUp.1 ⟨i.val + 2, by omega⟩ :=
      (div_le_iff₀ (RUp.2.2 _)).mp (hRUp_ratio ⟨i.val + 1, by omega⟩)
    calc c₁ i.val * (c₀ i.val) ^ (k - 1) * RUp.1 ⟨i.val + 1, by omega⟩
        ≤ (c₁ (i.val + 1) * (c₀ (i.val + 1)) ^ (k - 1)) *
            (α ^ m * RUp.1 ⟨i.val + 2, by omega⟩) :=
          mul_le_mul (mul_le_mul (hc₁_mono (by omega))
            (pow_le_pow_left₀ (hc₀_pos _).le (hc₀_mono (by omega)) _)
            (pow_nonneg (hc₀_pos _).le _) (hc₁_pos _).le) h3
            (RUp.2.2 _).le (mul_nonneg (hc₁_pos _).le (pow_nonneg (hc₀_pos _).le _))
      _ = α ^ m * (c₁ (i.val + 1) * (c₀ (i.val + 1)) ^ (k - 1) *
            RUp.1 ⟨i.val + 2, by omega⟩) := by ring
  have hind : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (s : Fin (n - 1)),
      (iteratedRadialSortedRoots hn hm (posTuplePow r m) k hk1 hkm).1 s ≤ (U k).1 s := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k ih =>
      intro hk1 hkm s
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [iteratedRadialSortedRoots_one]
        have hub := radialZeroStepSortedRoots_upper_bound hn (posTuplePow r m) RUp
          (fun i ↦ pow_le_pow_left₀ (r.2.2 i).le (hr i) m) hαm0 hαm1 hRUp_ratio s
        dsimp [U, c₁]
        simpa using hub
      · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        rw [iteratedRadialSortedRoots_succ hn hm (posTuplePow r m) hk1' hkm]
        have hub := radialStepSortedRoots_upper_bound hm
          (by omega : 1 ≤ m - k) (by omega : m - k ≤ m - 1)
          (iteratedRadialSortedRoots hn hm (posTuplePow r m) k hk1' (by omega))
          (U k) (ih hk1' (by omega)) hαm0 hαm1 (hU_ratio k) s
        refine hub.trans ?_
        dsimp [U, c₀]
        have hexp : k - 1 + 1 = k := by omega
        have hpow_k : c₀ s.val ^ k = c₀ s.val * c₀ s.val ^ (k - 1) := by
          conv_lhs => rw [← hexp]
          exact pow_succ' _ _
        dsimp [c₀] at hpow_k
        rw [hpow_k]
        ring_nf
        exact le_rfl
  have hm_bound := hind m hm le_rfl j
  have hpow_le :
      ((mthDerivRadialRadii hn hm r).1 j) ^ m ≤
        (min 1 (((j.val + 2 : ℕ) : ℝ) / (((j.val + 3 : ℕ) : ℝ) * (1 - α ^ m))) *
          rUpper.1 ⟨j.val + 1, by omega⟩) ^ m := by
    rw [mthDerivRadialRadii_pow_m hn hm r j]
    refine hm_bound.trans ?_
    dsimp [U, RUp, strictPosTuplePow]
    have hexp : m - 1 + 1 = m := by omega
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (rUpper.2.2 _).le m)
    calc c₁ j.val * c₀ j.val ^ (m - 1)
        ≤ c₁ j.val * c₁ j.val ^ (m - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc₀_pos _).le (hc₀_le_c₁ j.val) _)
            (hc₁_pos _).le
      _ = c₁ j.val ^ m := by rw [← pow_succ', hexp]
  exact le_of_pow_le_pow_left₀ (by omega : m ≠ 0)
    (mul_nonneg (hc₁_pos _).le (rUpper.2.2 _).le) hpow_le

/-- Specialization of `mthDerivRadialRadii_upper_bound` to `α = consecutiveRatioBound rUpper`. -/
theorem mthDerivRadialRadii_upper_bound_consecutiveRatio {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (r : PosOrderedTuple n) (rUpper : StrictOrderedPosTuple n)
    (hr : ∀ j : Fin n, r.1 j ≤ rUpper.1 j) (j : Fin (n - 1)) :
    (mthDerivRadialRadii hn hm r).1 j ≤
      min 1 (((j.val + 2 : ℕ) : ℝ) /
        (((j.val + 3 : ℕ) : ℝ) * (1 - consecutiveRatioBound rUpper ^ m))) *
        rUpper.1 ⟨j.val + 1, by omega⟩ :=
  mthDerivRadialRadii_upper_bound hn hm r rUpper hr
    (consecutiveRatioBound_nonneg rUpper) (consecutiveRatioBound_lt_one rUpper)
    (div_le_consecutiveRatioBound rUpper) j

/-- Lemma `\label{boundsmderivations}` (lower bound): if $r_j \le r_j^{(n)}$ for all
$1 \le j \le n$, then for all $1 \le j \le n - 1$,
$$R_j^{(n)} \ge \beta(j, \alpha^m)\, r_{j+1}.$$ -/
theorem mthDerivRadialRadii_lower_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (r : PosOrderedTuple n) (rLower : StrictOrderedPosTuple n)
    (hr : ∀ j : Fin n, rLower.1 j ≤ r.1 j) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hα : ∀ j : Fin (n - 1),
      rLower.1 ⟨j.val, by omega⟩ / rLower.1 ⟨j.val + 1, by omega⟩ ≤ α)
    (j₀ : Fin (n - 1)) :
    lowerBoundFactor (j₀.val + 1) (α ^ m) * rLower.1 ⟨j₀.val + 1, by omega⟩ ≤
      (mthDerivRadialRadii hn hm r).1 j₀ := by
  let RLow : StrictOrderedPosTuple n := strictPosTuplePow rLower m hm
  have hαm0 : 0 < α ^ m := pow_pos hα0 m
  have hαm1 : α ^ m < 1 := pow_lt_one₀ hα0.le hα1 (by omega)
  have hRLow_ratio : ∀ i : Fin (n - 1),
      RLow.1 ⟨i.val, by omega⟩ / RLow.1 ⟨i.val + 1, by omega⟩ ≤ α ^ m :=
    strictPosTuplePow_ratio_le hm rLower hα
  let γ₁ : ℕ → ℝ := fun s ↦ lowerBoundFactor (s + 2) (α ^ m)
  let γ₀ : ℕ → ℝ := fun s ↦ lowerBoundFactor (s + 1) (α ^ m)
  rcases eq_or_lt_of_le (lowerBoundFactor_nonneg (j₀.val + 1) (α ^ m)) with hγ0_eq | hγ0_pos
  · rw [← hγ0_eq, zero_mul]
    exact ((mthDerivRadialRadii hn hm r).2.2 j₀).le
  · have hγ₀_pos_ge : ∀ {s : ℕ}, j₀.val ≤ s → 0 < γ₀ s :=
      fun hs ↦ lt_of_lt_of_le hγ0_pos (lowerBoundFactor_mono_left (by omega) (α ^ m))
    have hγ₁_pos_ge : ∀ {s : ℕ}, j₀.val ≤ s → 0 < γ₁ s :=
      fun hs ↦ lt_of_lt_of_le (hγ₀_pos_ge hs) (lowerBoundFactor_mono_left (by omega) (α ^ m))
    have hγ₀_le_γ₁ : ∀ s : ℕ, γ₀ s ≤ γ₁ s :=
      fun s ↦ lowerBoundFactor_mono_left (by omega) (α ^ m)
    have hγ₁_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → γ₁ s₁ ≤ γ₁ s₂ :=
      fun hs ↦ lowerBoundFactor_mono_left (by omega) (α ^ m)
    have hγ₀_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → γ₀ s₁ ≤ γ₀ s₂ :=
      fun hs ↦ lowerBoundFactor_mono_left (by omega) (α ^ m)
    let rootZero : ℕ → ℝ := fun k ↦
      if hk : 1 ≤ k ∧ k ≤ m then
        (iteratedRadialSortedRoots hn hm (posTuplePow r m) k hk.1 hk.2).1 ⟨0, by omega⟩
      else 1
    have hrootZero_eq : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m),
        rootZero k = (iteratedRadialSortedRoots hn hm (posTuplePow r m) k hk1 hkm).1
          ⟨0, by omega⟩ := fun k hk1 hkm ↦ by
      dsimp [rootZero]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨hk1, hkm⟩)
    let stepZero : Finset ℕ := Finset.Icc 1 m
    let ε : ℝ := min ((γ₀ j₀.val) ^ m * RLow.1 ⟨j₀.val + 1, by omega⟩)
      (Finset.inf' stepZero ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩ rootZero)
    have hε_pos : 0 < ε := by
      refine lt_min (mul_pos (pow_pos (hγ₀_pos_ge le_rfl) m) (RLow.2.2 _)) ?_
      rw [Finset.lt_inf'_iff ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩]
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      rw [hrootZero_eq k hk'.1 hk'.2]
      exact (iteratedRadialSortedRoots hn hm (posTuplePow r m) k hk'.1 hk'.2).2.2 _
    have hε_le_RLow : ε ≤ (γ₀ j₀.val) ^ m * RLow.1 ⟨j₀.val + 1, by omega⟩ := min_le_left _ _
    have hε_le_root0 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m),
        ε ≤ (iteratedRadialSortedRoots hn hm (posTuplePow r m) k hk1 hkm).1 ⟨0, by omega⟩ := by
      intro k hk1 hkm
      refine (min_le_right _ _).trans ?_
      rw [← hrootZero_eq k hk1 hkm]
      exact Finset.inf'_le rootZero (Finset.mem_Icc.mpr ⟨hk1, hkm⟩)
    let Lval : ℕ → Fin (n - 1) → ℝ := fun k s ↦
      if s.val < j₀.val then ε * (α ^ m) ^ (j₀.val - s.val)
      else γ₁ s.val * (γ₀ s.val) ^ (k - 1) * RLow.1 ⟨s.val + 1, by omega⟩
    have hLval_pos : ∀ (k : ℕ) (s : Fin (n - 1)), 0 < Lval k s := fun k s ↦ by
      dsimp [Lval]
      split_ifs with hs
      · exact mul_pos hε_pos (pow_pos hαm0 _)
      · exact mul_pos (mul_pos (hγ₁_pos_ge (by omega)) (pow_pos (hγ₀_pos_ge (by omega)) _))
          (RLow.2.2 _)
    have hLval_ratio : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (i : Fin ((n - 1) - 1)),
        Lval k ⟨i.val, by omega⟩ / Lval k ⟨i.val + 1, by omega⟩ ≤ α ^ m := by
      intro k hk1 hkm i
      rw [div_le_iff₀ (hLval_pos k _)]
      dsimp [Lval]
      by_cases hi1 : i.val + 1 < j₀.val
      · have hi : i.val < j₀.val := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hi1)]
        have hexp : j₀.val - i.val = (j₀.val - (i.val + 1)) + 1 := by omega
        rw [hexp, pow_succ']
        ring_nf
        exact le_rfl
      · by_cases hi : i.val < j₀.val
        · have hij0 : i.val + 1 = j₀.val := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hi1 h)]
          have hexp : j₀.val - i.val = 1 := by omega
          rw [hexp, pow_one]
          simp only [hij0]
          have hγ₀_le1 : γ₀ j₀.val ≤ 1 := lowerBoundFactor_le_one _ _
          have hm_eq : m = (m - 1) + 1 := by omega
          have hpow_le : (γ₀ j₀.val) ^ m ≤ γ₁ j₀.val * (γ₀ j₀.val) ^ (k - 1) := by
            calc (γ₀ j₀.val) ^ m
                = γ₀ j₀.val * (γ₀ j₀.val) ^ (m - 1) := by conv_lhs => rw [hm_eq, pow_succ']
              _ ≤ γ₁ j₀.val * (γ₀ j₀.val) ^ (k - 1) :=
                  mul_le_mul (hγ₀_le_γ₁ j₀.val)
                    (pow_le_pow_of_le_one (hγ₀_pos_ge le_rfl).le hγ₀_le1 (by omega))
                    (pow_nonneg (hγ₀_pos_ge le_rfl).le _) (hγ₁_pos_ge le_rfl).le
          have hε_le_step : ε ≤ γ₁ j₀.val * (γ₀ j₀.val) ^ (k - 1) *
              RLow.1 ⟨j₀.val + 1, by omega⟩ :=
            hε_le_RLow.trans (mul_le_mul_of_nonneg_right hpow_le (RLow.2.2 _).le)
          calc ε * (α ^ m)
              = (α ^ m) * ε := by ring
            _ ≤ (α ^ m) * (γ₁ j₀.val * (γ₀ j₀.val) ^ (k - 1) *
                  RLow.1 ⟨j₀.val + 1, by omega⟩) :=
                mul_le_mul_of_nonneg_left hε_le_step hαm0.le
        · have hi_ge : j₀.val ≤ i.val := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hi1 h)]
          have h3 : RLow.1 ⟨i.val + 1, by omega⟩ ≤ α ^ m * RLow.1 ⟨i.val + 2, by omega⟩ :=
            (div_le_iff₀ (RLow.2.2 _)).mp (hRLow_ratio ⟨i.val + 1, by omega⟩)
          calc γ₁ i.val * (γ₀ i.val) ^ (k - 1) * RLow.1 ⟨i.val + 1, by omega⟩
              ≤ (γ₁ (i.val + 1) * (γ₀ (i.val + 1)) ^ (k - 1)) *
                  (α ^ m * RLow.1 ⟨i.val + 2, by omega⟩) :=
                mul_le_mul (mul_le_mul (hγ₁_mono (by omega))
                  (pow_le_pow_left₀ (hγ₀_pos_ge hi_ge).le (hγ₀_mono (by omega)) _)
                  (pow_nonneg (hγ₀_pos_ge hi_ge).le _) (hγ₁_pos_ge (by omega)).le)
                  h3 (RLow.2.2 _).le
                  (mul_nonneg (hγ₁_pos_ge (by omega)).le
                    (pow_nonneg (hγ₀_pos_ge (by omega)).le _))
            _ = α ^ m * (γ₁ (i.val + 1) * (γ₀ (i.val + 1)) ^ (k - 1) *
                  RLow.1 ⟨i.val + 2, by omega⟩) := by ring
    have hLval_strict : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m), StrictMono (Lval k) := by
      intro k hk1 hkm s₁ s₂ hs
      have hsucc : ∀ (d : ℕ) (hd : s₁.val + d + 1 < n - 1),
          Lval k ⟨s₁.val, by omega⟩ < Lval k ⟨s₁.val + d + 1, hd⟩ := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hstep := (div_le_iff₀ (hLval_pos k ⟨s₁.val + 1, hd⟩)).mp
            (hLval_ratio k hk1 hkm ⟨s₁.val, by omega⟩)
          have hrhs_pos := hLval_pos k ⟨s₁.val + 1, hd⟩
          have hlt : Lval k ⟨s₁.val, by omega⟩ < Lval k ⟨s₁.val + 1, hd⟩ := by nlinarith
          simpa using hlt
        | succ d ih =>
          intro hd
          have hstep := (div_le_iff₀ (hLval_pos k ⟨s₁.val + d + 2, hd⟩)).mp
            (hLval_ratio k hk1 hkm ⟨s₁.val + d + 1, by omega⟩)
          have hrhs_pos := hLval_pos k ⟨s₁.val + d + 2, hd⟩
          have hlt : Lval k ⟨s₁.val + d + 1, by omega⟩ < Lval k ⟨s₁.val + d + 2, hd⟩ := by
            nlinarith
          exact (ih (by omega)).trans (by simpa [Nat.add_assoc] using hlt)
      obtain ⟨d, hd⟩ : ∃ d, s₂.val = s₁.val + d + 1 := ⟨s₂.val - s₁.val - 1, by omega⟩
      rw [show s₂ = ⟨s₁.val + d + 1, by omega⟩ from Fin.ext hd]
      exact hsucc d (by omega)
    let L : (k : ℕ) → 1 ≤ k → k ≤ m → StrictOrderedPosTuple (n - 1) := fun k hk1 hkm ↦
      ⟨Lval k, ⟨hLval_strict k hk1 hkm, hLval_pos k⟩⟩
    have hind : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (s : Fin (n - 1)),
        (L k hk1 hkm).1 s ≤
          (iteratedRadialSortedRoots hn hm (posTuplePow r m) k hk1 hkm).1 s := by
      intro k
      induction k with
      | zero => intro hk1; omega
      | succ k ih =>
        intro hk1 hkm s
        by_cases hs : s.val < j₀.val
        · change Lval (k + 1) s ≤ _
          dsimp [Lval]
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)]
          calc ε * (α ^ m) ^ (j₀.val - s.val)
              ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hαm0.le hαm1.le) hε_pos.le
            _ = ε := mul_one ε
            _ ≤ (iteratedRadialSortedRoots hn hm (posTuplePow r m) (k + 1) hk1 hkm).1
                  ⟨0, by omega⟩ := hε_le_root0 (k + 1) hk1 hkm
            _ ≤ (iteratedRadialSortedRoots hn hm (posTuplePow r m) (k + 1) hk1 hkm).1 s :=
                (iteratedRadialSortedRoots hn hm (posTuplePow r m) (k + 1) hk1 hkm).2.1
                  (Fin.mk_le_mk.mpr (Nat.zero_le _))
        · rcases eq_or_ne k 0 with rfl | hk0
          · rw [iteratedRadialSortedRoots_one]
            have hlb := radialZeroStepSortedRoots_lower_bound hn (posTuplePow r m) RLow
              (fun i ↦ pow_le_pow_left₀ (rLower.2.2 i).le (hr i) m) hαm0 hαm1 hRLow_ratio s
            change Lval 1 s ≤ _
            dsimp [Lval, γ₁]
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)]
            simpa using hlb
          · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            rw [iteratedRadialSortedRoots_succ hn hm (posTuplePow r m) hk1' hkm]
            have hlb := radialStepSortedRoots_lower_bound hm
              (by omega : 1 ≤ m - k)
              (iteratedRadialSortedRoots hn hm (posTuplePow r m) k hk1' (by omega))
              (L k hk1' (by omega)) (ih hk1' (by omega)) hαm0 hαm1 (hLval_ratio k hk1' (by omega)) s
            refine le_trans ?_ hlb
            change Lval (k + 1) s ≤ γ₀ s.val * Lval k s
            dsimp [Lval]
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hs h),
              ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)]
            have hexp : k - 1 + 1 = k := by omega
            have hpow_k : γ₀ s.val ^ k = γ₀ s.val * γ₀ s.val ^ (k - 1) := by
              conv_lhs => rw [← hexp]
              exact pow_succ' _ _
            rw [hpow_k]
            ring_nf
            exact le_rfl
    have hm_bound := hind m hm le_rfl j₀
    have hpow_le :
        (lowerBoundFactor (j₀.val + 1) (α ^ m) * rLower.1 ⟨j₀.val + 1, by omega⟩) ^ m ≤
          ((mthDerivRadialRadii hn hm r).1 j₀) ^ m := by
      rw [mthDerivRadialRadii_pow_m hn hm r j₀]
      refine le_trans ?_ hm_bound
      change (γ₀ j₀.val * rLower.1 ⟨j₀.val + 1, by omega⟩) ^ m ≤ Lval m j₀
      dsimp [Lval, RLow, strictPosTuplePow]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl j₀.val h), mul_pow]
      have hm_eq : m = (m - 1) + 1 := by omega
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (rLower.2.2 _).le m)
      calc (γ₀ j₀.val) ^ m
          = γ₀ j₀.val * (γ₀ j₀.val) ^ (m - 1) := by conv_lhs => rw [hm_eq, pow_succ']
        _ ≤ γ₁ j₀.val * (γ₀ j₀.val) ^ (m - 1) :=
            mul_le_mul_of_nonneg_right (hγ₀_le_γ₁ j₀.val)
              (pow_nonneg (hγ₀_pos_ge le_rfl).le _)
    exact le_of_pow_le_pow_left₀ (by omega : m ≠ 0)
      ((mthDerivRadialRadii hn hm r).2.2 j₀).le hpow_le

/-- Specialization of `mthDerivRadialRadii_lower_bound` to `α = consecutiveRatioBound rLower`. -/
theorem mthDerivRadialRadii_lower_bound_consecutiveRatio {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (r : PosOrderedTuple n) (rLower : StrictOrderedPosTuple n)
    (hr : ∀ j : Fin n, rLower.1 j ≤ r.1 j) (j : Fin (n - 1)) :
    lowerBoundFactor (j.val + 1) (consecutiveRatioBound rLower ^ m) *
        rLower.1 ⟨j.val + 1, by omega⟩ ≤
      (mthDerivRadialRadii hn hm r).1 j :=
  mthDerivRadialRadii_lower_bound hn hm r rLower hr
    (consecutiveRatioBound_pos hn rLower) (consecutiveRatioBound_lt_one rLower)
    (div_le_consecutiveRatioBound rLower) j

end BoundsMDerivations

end Papers.arxiv_2506_06263
