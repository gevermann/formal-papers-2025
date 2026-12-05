module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, Gjergji Zaimi, "Extremal diameters of 3-coloring graphs of trees", arXiv:2512.03789,
   https://arxiv.org/abs/2512.03789. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Insert
public import Papers.arxiv_2512_03789.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Median Values of Maximum-Norm Balanced Labelings

This module formalizes Section 3 (`sec:median`) of `arXiv:2512.03789`: label multiplicities,
cumulative label counts, the shifted $L_1$-norm $\Phi(k) = \|h + k\|_1$, its forward difference
$\Delta_k = \Phi(k + 1) - \Phi(k)$, the median $M$ of vertex labels, the minimizer characterization
of $\Phi$, lattice restriction of convex functions on $\mathbb{Z}$, and the median control theorem
showing that $|M| \in \{1, 3/2, 2\}$ (and $M \in \{1, 3/2, 2\}$ when $M \ge 0$) for any
maximum-norm balanced labeling of a tree.

## Main declarations

- `Papers.arxiv_2512_03789.labelMultiplicity`: vertex count $a_i$ with label $i$.
- `Papers.arxiv_2512_03789.countGe`, `Papers.arxiv_2512_03789.countLe`: cumulative vertex
  counts $A_{\ge t}$ and $A_{\le t}$.
- `Papers.arxiv_2512_03789.shiftNorm`, `Papers.arxiv_2512_03789.forwardDiff`: shifted norm
  $\Phi(k) = \|h + k\|_1$ and forward difference $\Delta_k = \Phi(k + 1) - \Phi(k)$.
- `Papers.arxiv_2512_03789.labelMedian`: median $M \in \mathbb{Q}$ of the multiset of labels.
- `Papers.arxiv_2512_03789.isGlobalMinShiftNorm_iff`: characterization of integer minimizers of
  $\Phi$ in terms of $M$.
- `Papers.arxiv_2512_03789.lattice_min_attained_at_adjacent`,
  `Papers.arxiv_2512_03789.lattice_min_attained_at_adjacent_real`, and
  `Papers.arxiv_2512_03789.lattice_min_attained_on_arithProg`: minimum of a convex function on
  $\mathbb{Z}$ with global minimum at $0$ restricted to an arithmetic progression not containing
  $0$ (`lem:lattice`).
- `Papers.arxiv_2512_03789.IsMaxBalanced`: balanced labelings attaining the maximum $L_1$-norm.
- `Papers.arxiv_2512_03789.abs_labelMedian_mem_of_isMaxBalanced`: $|M| \in \{1, 3/2, 2\}$ for any
  maximum-norm balanced labeling of a tree.

## Source correspondence

- Section 3 (`3-coloring-diameter-v2.tex`, lines 296--404): `lem:minimizer`, `lem:lattice`, and
  `lem:median-control`.

## Formalization notes

- Lemma 3.3 (`lem:median-control`, `3-coloring-diameter-v2.tex:346`, `arXiv:2512.03789`):
  the printed statement asserts $M \in \{1, \frac{3}{2}, 2\}$ without restricting to $M \ge 0$
  (which the proof immediately assumes after replacing $h$ with $-h$); see
  `Papers/arxiv_2512_03789/README.md` (`## Formalization Notes`),
  `Papers.arxiv_2512_03789.neg_path7_median_counterexample`,
  `Papers.arxiv_2512_03789.abs_labelMedian_mem_of_isMaxBalanced`, and
  `Papers.arxiv_2512_03789.labelMedian_mem_of_nonneg_of_isMaxBalanced`.
-/

@[expose] public section

namespace Papers.arxiv_2512_03789

open SimpleGraph Finset

variable {V : Type*}

section Quantities

/-- The number $a_i$ of vertices with label equal to `i`. -/
def labelMultiplicity [Fintype V] (h : V → ℤ) (i : ℤ) : ℕ :=
  (Finset.univ.filter fun v ↦ h v = i).card

/-- The number $A_{\ge t}$ of vertices with label at least `t`. -/
def countGe [Fintype V] (h : V → ℤ) (t : ℤ) : ℕ :=
  (Finset.univ.filter fun v ↦ t ≤ h v).card

/-- The number $A_{\le t}$ of vertices with label at most `t`. -/
def countLe [Fintype V] (h : V → ℤ) (t : ℤ) : ℕ :=
  (Finset.univ.filter fun v ↦ h v ≤ t).card

lemma labelMultiplicity_def [Fintype V] (h : V → ℤ) (i : ℤ) :
    labelMultiplicity h i = (Finset.univ.filter fun v ↦ h v = i).card :=
  rfl

lemma countGe_def [Fintype V] (h : V → ℤ) (t : ℤ) :
    countGe h t = (Finset.univ.filter fun v ↦ t ≤ h v).card :=
  rfl

lemma countLe_def [Fintype V] (h : V → ℤ) (t : ℤ) :
    countLe h t = (Finset.univ.filter fun v ↦ h v ≤ t).card :=
  rfl

/-- The shifted $L_1$-norm $\Phi(k) = \|h + k\|_1 = \sum_{v \in V} |h(v) + k|$. -/
def shiftNorm [Fintype V] (h : V → ℤ) (k : ℤ) : ℕ :=
  l1Norm (fun v ↦ h v + k)

/-- The forward difference $\Delta_k = \Phi(k + 1) - \Phi(k)$ of the shifted $L_1$-norm. -/
def forwardDiff [Fintype V] (h : V → ℤ) (k : ℤ) : ℤ :=
  (shiftNorm h (k + 1) : ℤ) - (shiftNorm h k : ℤ)

lemma forwardDiff_def [Fintype V] (h : V → ℤ) (k : ℤ) :
    forwardDiff h k = (shiftNorm h (k + 1) : ℤ) - (shiftNorm h k : ℤ) :=
  rfl

lemma shiftNorm_def [Fintype V] (h : V → ℤ) (k : ℤ) :
    shiftNorm h k = l1Norm (fun v ↦ h v + k) :=
  rfl

@[simp]
lemma shiftNorm_zero [Fintype V] (h : V → ℤ) :
    shiftNorm h 0 = l1Norm h := by
  simp [shiftNorm]

lemma shiftNorm_neg_apply [Fintype V] (h : V → ℤ) (k : ℤ) :
    shiftNorm (-h) k = shiftNorm h (-k) := by
  simp only [shiftNorm, l1Norm_def, Pi.neg_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 : -h v + k = -(h v + -k) := by ring
  rw [h1, Int.natAbs_neg]

lemma countGe_le_card [Fintype V] (h : V → ℤ) (t : ℤ) :
    countGe h t ≤ Fintype.card V :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

lemma countLe_le_card [Fintype V] (h : V → ℤ) (t : ℤ) :
    countLe h t ≤ Fintype.card V :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

lemma countGe_add_countLe_sub_one [Fintype V] (h : V → ℤ) (t : ℤ) :
    countGe h t + countLe h (t - 1) = Fintype.card V := by
  have hiff : ∀ v : V, ¬ t ≤ h v ↔ h v ≤ t - 1 := fun v ↦ by omega
  simpa only [countGe, countLe, hiff, Finset.card_univ] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun v ↦ t ≤ h v)

lemma countGe_eq_labelMultiplicity_add_countGe_succ [Fintype V] (h : V → ℤ) (t : ℤ) :
    countGe h t = labelMultiplicity h t + countGe h (t + 1) := by
  have hpt : ∀ v : V, (if t ≤ h v then 1 else 0) =
      (if h v = t then 1 else 0) + (if t + 1 ≤ h v then 1 else 0) := by
    intro v
    split_ifs <;> omega
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun v _ ↦ hpt v
  simpa only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, countGe,
    labelMultiplicity] using hsum

/-- Formula $\Delta_k = 2 A_{\ge -k} - |V|$ for the forward difference of $\Phi(k)$. -/
theorem forwardDiff_eq [Fintype V] (h : V → ℤ) (k : ℤ) :
    forwardDiff h k = 2 * (countGe h (-k) : ℤ) - (Fintype.card V : ℤ) := by
  have hstep : ∀ c : ℤ, |c + (k + 1)| - |c + k| = if -k ≤ c then 1 else -1 := by
    intro c
    split_ifs with hc
    · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; ring
    · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; ring
  have hsum : (∑ v : V, (if -k ≤ h v then (1 : ℤ) else -1)) =
      2 * (countGe h (-k) : ℤ) - (Fintype.card V : ℤ) := by
    have hsplit : ∀ v : V, (if -k ≤ h v then (1 : ℤ) else -1) =
        2 * (if -k ≤ h v then (1 : ℤ) else 0) - 1 := by
      intro v; split_ifs <;> ring
    simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, countGe]
  rw [forwardDiff, shiftNorm, shiftNorm, natCast_l1Norm, natCast_l1Norm,
    ← Finset.sum_sub_distrib]
  simp only [hstep]
  exact hsum

/-- Monotonicity (convexity) of the forward difference $\Delta_k$. -/
theorem forwardDiff_mono [Fintype V] (h : V → ℤ) (k₁ k₂ : ℤ) (hk : k₁ ≤ k₂) :
    forwardDiff h k₁ ≤ forwardDiff h k₂ := by
  rw [forwardDiff_eq, forwardDiff_eq]
  have hsub : (Finset.univ.filter fun v ↦ -k₁ ≤ h v) ⊆
      (Finset.univ.filter fun v ↦ -k₂ ≤ h v) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  have hle : (countGe h (-k₁) : ℤ) ≤ (countGe h (-k₂) : ℤ) :=
    Int.ofNat_le.mpr (Finset.card_le_card hsub)
  linarith

lemma forwardDiff_neg_neg_one [Fintype V] (h : V → ℤ) :
    forwardDiff (-h) (-1) = -forwardDiff h 0 := by
  simp only [forwardDiff, shiftNorm_neg_apply, neg_add_cancel, neg_zero, neg_neg, zero_add]
  ring

lemma forwardDiff_neg_zero [Fintype V] (h : V → ℤ) :
    forwardDiff (-h) 0 = -forwardDiff h (-1) := by
  simp only [forwardDiff, shiftNorm_neg_apply, zero_add, neg_zero, neg_add_cancel]
  ring

private lemma natCast_l1Norm_sub_shiftNorm_neg_three [Fintype V] (h : V → ℤ) :
    (l1Norm h : ℤ) - (shiftNorm h (-3) : ℤ) =
      -3 * (Fintype.card V : ℤ) + 2 * (labelMultiplicity h 1 : ℤ) +
        4 * (labelMultiplicity h 2 : ℤ) + 6 * (countGe h 3 : ℤ) := by
  have hpt : ∀ c : ℤ, |c| - |c + -3| =
      -3 + 2 * (if c = 1 then (1 : ℤ) else 0) +
        4 * (if c = 2 then (1 : ℤ) else 0) + 6 * (if 3 ≤ c then (1 : ℤ) else 0) := by
    intro c
    by_cases hc1 : c = 1
    · subst hc1; norm_num
    · by_cases hc2 : c = 2
      · subst hc2; norm_num
      · by_cases hc3 : 3 ≤ c
        · simp only [hc1, hc2, hc3, ↓reduceIte, abs_of_nonneg (by omega : 0 ≤ c),
            abs_of_nonneg (by omega : 0 ≤ c + -3)]
          ring
        · simp only [hc1, hc2, hc3, ↓reduceIte, abs_of_nonpos (by omega : c ≤ 0),
            abs_of_nonpos (by omega : c + -3 ≤ 0)]
          ring
  rw [shiftNorm, natCast_l1Norm, natCast_l1Norm, ← Finset.sum_sub_distrib]
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, labelMultiplicity, countGe]
  ring

end Quantities

section Convexity

/-- Lattice restriction (`lem:lattice`): if $f \colon \mathbb{Z} \to \mathbb{Z}$ has monotone
forward differences and attains a global minimum at $0$, and $u < 0 < v$, then $f(u) \le f(z)$ for
all $z \le u$ and $f(v) \le f(z)$ for all $z \ge v$. -/
theorem lattice_min_attained_at_adjacent (f : ℤ → ℤ)
    (hf0 : ∀ m : ℤ, f 0 ≤ f m)
    (hconv : ∀ a b : ℤ, a ≤ b → f (a + 1) - f a ≤ f (b + 1) - f b)
    {u v : ℤ} (hu : u < 0) (hv : 0 < v) :
    (∀ z : ℤ, z ≤ u → f u ≤ f z) ∧ (∀ z : ℤ, v ≤ z → f v ≤ f z) := by
  have hnonneg_step : ∀ k : ℕ, 0 ≤ f ((k : ℤ) + 1) - f (k : ℤ) := by
    intro k
    have h0 : 0 ≤ f 1 - f 0 := by linarith [hf0 1]
    have hc := hconv 0 (k : ℤ) (Int.natCast_nonneg k)
    simp only [zero_add] at hc
    linarith
  have hnonpos_step : ∀ k : ℕ, f (-(k : ℤ)) - f (-(k : ℤ) - 1) ≤ 0 := by
    intro k
    have h0 : f 0 - f (-1) ≤ 0 := by linarith [hf0 (-1)]
    have hc := hconv (-(k : ℤ) - 1) (-1) (by linarith [Int.natCast_nonneg k])
    have heq : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    have heq0 : (-1 : ℤ) + 1 = 0 := by ring
    rw [heq, heq0] at hc
    linarith
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, z = u - (d : ℤ) := ⟨(u - z).toNat, by omega⟩
    subst hd
    clear hz
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨k, hk⟩ : ∃ k : ℕ, u - (d : ℤ) = -(k : ℤ) := ⟨(-u + d).toNat, by omega⟩
      have hs := hnonpos_step k
      rw [← hk] at hs
      have hsub : u - ((d + 1 : ℕ) : ℤ) = u - (d : ℤ) - 1 := by push_cast; ring
      rw [hsub]
      linarith
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, z = v + (d : ℤ) := ⟨(z - v).toNat, by omega⟩
    subst hd
    clear hz
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨k, hk⟩ : ∃ k : ℕ, v + (d : ℤ) = (k : ℤ) := ⟨(v + d).toNat, by omega⟩
      have hs := hnonneg_step k
      rw [← hk] at hs
      have hadd : v + ((d + 1 : ℕ) : ℤ) = v + (d : ℤ) + 1 := by push_cast; ring
      rw [hadd]
      linarith

/-- Real-valued monotonicity on rays (`lem:lattice`): if $f \colon \mathbb{Z} \to \mathbb{R}$
has monotone forward differences and attains a global minimum at $0$, and $u < 0 < v$, then
$f(u) \le f(z)$ for all $z \le u$ and $f(v) \le f(z)$ for all $z \ge v$. -/
theorem lattice_min_attained_at_adjacent_real (f : ℤ → ℝ)
    (hf0 : ∀ m : ℤ, f 0 ≤ f m)
    (hconv : ∀ a b : ℤ, a ≤ b → f (a + 1) - f a ≤ f (b + 1) - f b)
    {u v : ℤ} (hu : u < 0) (hv : 0 < v) :
    (∀ z : ℤ, z ≤ u → f u ≤ f z) ∧ (∀ z : ℤ, v ≤ z → f v ≤ f z) := by
  have hnonneg_step : ∀ k : ℕ, 0 ≤ f ((k : ℤ) + 1) - f (k : ℤ) := by
    intro k
    have h0 : 0 ≤ f 1 - f 0 := by linarith [hf0 1]
    have hc := hconv 0 (k : ℤ) (Int.natCast_nonneg k)
    simp only [zero_add] at hc
    linarith
  have hnonpos_step : ∀ k : ℕ, f (-(k : ℤ)) - f (-(k : ℤ) - 1) ≤ 0 := by
    intro k
    have h0 : f 0 - f (-1) ≤ 0 := by linarith [hf0 (-1)]
    have hc := hconv (-(k : ℤ) - 1) (-1) (by linarith [Int.natCast_nonneg k])
    have heq : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    have heq0 : (-1 : ℤ) + 1 = 0 := by ring
    rw [heq, heq0] at hc
    linarith
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, z = u - (d : ℤ) := ⟨(u - z).toNat, by omega⟩
    subst hd
    clear hz
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨k, hk⟩ : ∃ k : ℕ, u - (d : ℤ) = -(k : ℤ) := ⟨(-u + d).toNat, by omega⟩
      have hs := hnonpos_step k
      rw [← hk] at hs
      have hsub : u - ((d + 1 : ℕ) : ℤ) = u - (d : ℤ) - 1 := by push_cast; ring
      rw [hsub]
      linarith
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, z = v + (d : ℤ) := ⟨(z - v).toNat, by omega⟩
    subst hd
    clear hz
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨k, hk⟩ : ∃ k : ℕ, v + (d : ℤ) = (k : ℤ) := ⟨(v + d).toNat, by omega⟩
      have hs := hnonneg_step k
      rw [← hk] at hs
      have hadd : v + ((d + 1 : ℕ) : ℤ) = v + (d : ℤ) + 1 := by push_cast; ring
      rw [hadd]
      linarith

/-- Lattice restriction (`lem:lattice`): if $f \colon \mathbb{Z} \to \mathbb{R}$ is convex with
a global minimum at $0$ and $L = \{r + dm : m \in \mathbb{Z}\}$ ($d > 0$) is an arithmetic
progression not containing $0$, then there exist adjacent lattice points $u < 0 < v$ in $L$
with $v - u = d$ such that every $z \in L$ satisfies $z \le u$ or $v \le z$, and
$\min(f(u), f(v)) \le f(z)$ for all $z \in L$. -/
theorem lattice_min_attained_on_arithProg (f : ℤ → ℝ)
    (hf0 : ∀ m : ℤ, f 0 ≤ f m)
    (hconv : ∀ a b : ℤ, a ≤ b → f (a + 1) - f a ≤ f (b + 1) - f b)
    {L : Set ℤ} {r d : ℤ} (hL : L = Set.range fun m : ℤ ↦ r + d * m)
    (hd : 0 < d) (h0 : (0 : ℤ) ∉ L) :
    ∃ u v : ℤ, u ∈ L ∧ v ∈ L ∧ u < 0 ∧ 0 < v ∧ v - u = d ∧
      (∀ z ∈ L, z ≤ u ∨ v ≤ z) ∧ ∀ z ∈ L, min (f u) (f v) ≤ f z := by
  let q : ℤ := (-r) / d
  let u : ℤ := r + d * q
  let v : ℤ := r + d * (q + 1)
  have huL : u ∈ L := by rw [hL]; exact ⟨q, rfl⟩
  have hvL : v ∈ L := by rw [hL]; exact ⟨q + 1, rfl⟩
  have hdiv : d * q + (-r) % d = -r := Int.mul_ediv_add_emod (-r) d
  have hrem_nonneg : 0 ≤ (-r) % d := Int.emod_nonneg (-r) (by omega)
  have hrem_lt : (-r) % d < d := Int.emod_lt_of_pos (-r) hd
  have hu_eq : u = -((-r) % d) := by dsimp [u]; omega
  have hu_ne : u ≠ 0 := fun hu0 ↦ h0 (hu0 ▸ huL)
  have hu : u < 0 := by omega
  have hvu : v - u = d := by dsimp [u, v]; ring
  have hv : 0 < v := by omega
  have hpart : ∀ z ∈ L, z ≤ u ∨ v ≤ z := by
    intro z hz
    rw [hL] at hz
    obtain ⟨m, rfl⟩ := hz
    rcases le_or_gt m q with hm | hm
    · left
      have hmul : d * m ≤ d * q := mul_le_mul_of_nonneg_left hm hd.le
      dsimp [u]
      omega
    · right
      have hmul : d * (q + 1) ≤ d * m := mul_le_mul_of_nonneg_left (by omega) hd.le
      dsimp [v]
      omega
  obtain ⟨hleft, hright⟩ := lattice_min_attained_at_adjacent_real f hf0 hconv hu hv
  refine ⟨u, v, huL, hvL, hu, hv, hvu, hpart, fun z hz ↦ ?_⟩
  rcases hpart z hz with hzu | hvz
  · exact min_le_of_left_le (hleft z hzu)
  · exact min_le_of_right_le (hright z hvz)

private lemma isGlobalMin_iff_forwardDiff (f : ℤ → ℤ)
    (hconv : ∀ a b : ℤ, a ≤ b → f (a + 1) - f a ≤ f (b + 1) - f b) (k : ℤ) :
    (∀ m : ℤ, f k ≤ f m) ↔ f k - f (k - 1) ≤ 0 ∧ 0 ≤ f (k + 1) - f k := by
  refine ⟨fun hmin ↦ ⟨by linarith [hmin (k - 1)], by linarith [hmin (k + 1)]⟩, ?_⟩
  rintro ⟨hleft, hright⟩ m
  rcases le_total k m with hkm | hmk
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, m = k + (d : ℤ) := ⟨(m - k).toNat, by omega⟩
    subst hd
    clear hkm
    induction d with
    | zero => simp
    | succ d ih =>
      have hc := hconv k (k + (d : ℤ)) (by linarith [Int.natCast_nonneg d])
      have hadd : k + ((d + 1 : ℕ) : ℤ) = k + (d : ℤ) + 1 := by push_cast; ring
      rw [hadd]
      linarith
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, m = k - (d : ℤ) := ⟨(k - m).toNat, by omega⟩
    subst hd
    clear hmk
    induction d with
    | zero => simp
    | succ d ih =>
      have hc := hconv (k - (d : ℤ) - 1) (k - 1) (by linarith [Int.natCast_nonneg d])
      have heq1 : k - (d : ℤ) - 1 + 1 = k - (d : ℤ) := by ring
      have heq2 : k - 1 + 1 = k := by ring
      rw [heq1, heq2] at hc
      have hsub : k - ((d + 1 : ℕ) : ℤ) = k - (d : ℤ) - 1 := by push_cast; ring
      rw [hsub]
      linarith

private lemma isGlobalMinShiftNorm_iff_forwardDiff [Fintype V] (h : V → ℤ) (k : ℤ) :
    (∀ m : ℤ, shiftNorm h k ≤ shiftNorm h m) ↔
      forwardDiff h (k - 1) ≤ 0 ∧ 0 ≤ forwardDiff h k := by
  have heq : (∀ m : ℤ, shiftNorm h k ≤ shiftNorm h m) ↔
      (∀ m : ℤ, (shiftNorm h k : ℤ) ≤ (shiftNorm h m : ℤ)) :=
    forall_congr' fun _ ↦ Int.ofNat_le.symm
  rw [heq, isGlobalMin_iff_forwardDiff (fun m ↦ (shiftNorm h m : ℤ))
    (fun a b hab ↦ forwardDiff_mono h a b hab) k]
  have hpred : k - 1 + 1 = k := by ring
  simp only [forwardDiff, hpred]

end Convexity

section MedianAndContiguity

/-- The sorted list of vertex labels of `h`. -/
def sortedLabels [Fintype V] (h : V → ℤ) : List ℤ :=
  (Finset.univ.val.map h).sort (· ≤ ·)

/-- The median $M \in \frac{1}{2}\mathbb{Z}$ of the multiset of vertex labels of `h`. -/
def labelMedian [Fintype V] (h : V → ℤ) : ℚ :=
  let s := sortedLabels h
  let n := Fintype.card V
  if n % 2 = 1 then
    (s[n / 2]! : ℚ)
  else
    ((s[n / 2 - 1]! : ℚ) + (s[n / 2]! : ℚ)) / 2

lemma sortedLabels_def [Fintype V] (h : V → ℤ) :
    sortedLabels h = (Finset.univ.val.map h).sort (· ≤ ·) :=
  rfl

lemma labelMedian_def [Fintype V] (h : V → ℤ) :
    labelMedian h =
      if Fintype.card V % 2 = 1 then
        ((sortedLabels h)[Fintype.card V / 2]! : ℚ)
      else
        (((sortedLabels h)[Fintype.card V / 2 - 1]! : ℚ) +
          ((sortedLabels h)[Fintype.card V / 2]! : ℚ)) / 2 :=
  rfl

lemma sortedLabels_length [Fintype V] (h : V → ℤ) :
    (sortedLabels h).length = Fintype.card V := by
  simp [sortedLabels]

lemma sortedLabels_pairwise [Fintype V] (h : V → ℤ) :
    (sortedLabels h).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ (· ≤ ·)

lemma mem_sortedLabels_iff [Fintype V] (h : V → ℤ) (z : ℤ) :
    z ∈ sortedLabels h ↔ ∃ v : V, h v = z := by
  simp [sortedLabels]

private lemma sortedLabels_monotone [Fintype V] (h : V → ℤ) {i j : ℕ}
    (hij : i ≤ j) (hj : j < (sortedLabels h).length) :
    (sortedLabels h)[i]'(Nat.lt_of_le_of_lt hij hj) ≤ (sortedLabels h)[j]'hj :=
  (sortedLabels_pairwise h).rel_get_of_le hij

private lemma countGe_eq_countP_sortedLabels [Fintype V] (h : V → ℤ) (t : ℤ) :
    countGe h t = (sortedLabels h).countP (fun x ↦ decide (t ≤ x)) := by
  have h1 : (Finset.univ.filter fun v ↦ t ≤ h v).card =
      Multiset.card ((Finset.univ.val.map h).filter fun x ↦ t ≤ x) := by
    simp only [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [countGe, h1, ← Multiset.countP_eq_card_filter,
    ← Multiset.sort_eq (Finset.univ.val.map h) (· ≤ ·), Multiset.coe_countP]
  rfl

private lemma le_countP_of_ge_at {l : List ℤ} (hp : l.Pairwise (· ≤ ·)) {i : ℕ}
    (hi : i < l.length) {t : ℤ} (ht : t ≤ l[i]) :
    l.length - i ≤ l.countP (fun x ↦ decide (t ≤ x)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hp
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at ht
      simp only [List.length_cons, Nat.sub_zero, List.countP_cons, decide_eq_true ht, ↓reduceIte]
      have hlen : l.countP (fun x ↦ decide (t ≤ x)) = l.length := by
        rw [List.countP_eq_length]
        intro x hx
        exact decide_eq_true (ht.trans (hp.1 x hx))
      omega
    | succ i =>
      simp only [List.length_cons, Nat.add_sub_add_right, List.countP_cons, decide_eq_true_eq]
      have ih' := ih hp.2 (Nat.lt_of_succ_lt_succ hi) ht
      split_ifs <;> omega

private lemma countP_le_of_lt_at {l : List ℤ} (hp : l.Pairwise (· ≤ ·)) {i : ℕ}
    (hi : i < l.length) {t : ℤ} (ht : l[i] < t) :
    l.countP (fun x ↦ decide (t ≤ x)) ≤ l.length - (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hp
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at ht
      simp only [List.length_cons, Nat.zero_add, List.countP_cons, decide_eq_true_eq,
        show ¬ t ≤ a by omega, ↓reduceIte, Nat.add_zero]
      exact List.countP_le_length
    | succ i =>
      simp only [List.getElem_cons_succ] at ht
      have ha : ¬ t ≤ a := by
        have hai : a ≤ l[i]'(Nat.lt_of_succ_lt_succ hi) := hp.1 _ (List.getElem_mem _)
        omega
      simp only [List.length_cons, Nat.add_sub_add_right, List.countP_cons, decide_eq_true_eq,
        ha, ↓reduceIte, Nat.add_zero]
      exact ih hp.2 (Nat.lt_of_succ_lt_succ hi) ht

private lemma sub_le_countGe_iff_le_sortedLabels_getElem [Fintype V] (h : V → ℤ) {i : ℕ}
    (hi : i < (sortedLabels h).length) (t : ℤ) :
    Fintype.card V - i ≤ countGe h t ↔ t ≤ (sortedLabels h)[i]'hi := by
  rw [countGe_eq_countP_sortedLabels, ← sortedLabels_length h]
  refine ⟨fun hge ↦ ?_, le_countP_of_ge_at (sortedLabels_pairwise h) hi⟩
  by_contra hlt
  have hle := countP_le_of_lt_at (sortedLabels_pairwise h) hi (t := t) (by omega)
  omega

/-- Intermediate value / contiguity property for labelings of connected graphs: if $u, w \in V$
satisfy $h(u) \le z \le h(w)$, then some vertex $v \in V$ has $h(v) = z$. -/
theorem mem_Icc_min_max_of_isLabeling {G : SimpleGraph V} (hconn : G.Connected)
    {h : V → ℤ} (hh : IsLabeling G h) {u w : V} {z : ℤ} (hu : h u ≤ z) (hw : z ≤ h w) :
    ∃ v : V, h v = z := by
  obtain ⟨p⟩ := hconn.preconnected u w
  revert hu hw
  induction p with
  | @nil u => intro hu hw; exact ⟨u, by omega⟩
  | @cons u u' w hadj q ih =>
    intro hu hw
    have hstep := hh hadj
    rw [abs_le] at hstep
    by_cases hu' : h u' ≤ z
    · exact ih hu' hw
    · exact ⟨u, by omega⟩

/-- Consecutive entries in the sorted list of labels of a connected graph differ by at most `1`. -/
lemma sortedLabels_getElem_succ_le [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {h : V → ℤ} (hh : IsLabeling G h) {i : ℕ} (hi : i + 1 < (sortedLabels h).length) :
    (sortedLabels h)[i + 1]'hi ≤ (sortedLabels h)[i]'(Nat.lt_of_succ_lt hi) + 1 := by
  by_contra hgap
  have h1 : (sortedLabels h)[i]'(Nat.lt_of_succ_lt hi) ∈ sortedLabels h := List.getElem_mem _
  have h2 : (sortedLabels h)[i + 1]'hi ∈ sortedLabels h := List.getElem_mem _
  obtain ⟨u, hu⟩ := (mem_sortedLabels_iff h _).mp h1
  obtain ⟨w, hw⟩ := (mem_sortedLabels_iff h _).mp h2
  set z := (sortedLabels h)[i]'(Nat.lt_of_succ_lt hi) + 1
  have huz : h u ≤ z := by simp only [z]; omega
  have hzw : z ≤ h w := by simp only [z]; omega
  obtain ⟨v, hv⟩ := mem_Icc_min_max_of_isLabeling hconn hh huz hzw
  have hzmem : z ∈ sortedLabels h := (mem_sortedLabels_iff h z).mpr ⟨v, hv⟩
  obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp hzmem
  rcases le_or_gt j i with hji | hij
  · have hi_lt : i < (sortedLabels h).length := Nat.lt_of_succ_lt hi
    have hmono := sortedLabels_monotone h hji hi_lt
    simp only [z] at hzj
    omega
  · have hmono := sortedLabels_monotone h (Nat.succ_le_of_lt hij) hj
    simp only [Nat.succ_eq_add_one, z] at hmono hzj
    omega

private lemma sortedLabels_neg [Fintype V] (h : V → ℤ) :
    sortedLabels (-h) = ((sortedLabels h).map fun x ↦ -x).reverse := by
  have hperm : ((sortedLabels h).map fun x ↦ -x).reverse.Perm (sortedLabels (-h)) := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_reverse, ← Multiset.map_coe, sortedLabels,
      sortedLabels, Multiset.sort_eq, Multiset.sort_eq, Multiset.map_map]
    rfl
  have hpair : (((sortedLabels h).map fun x ↦ -x).reverse).Pairwise (· ≤ ·) := by
    rw [List.pairwise_reverse, List.pairwise_map]
    exact (sortedLabels_pairwise h).imp fun {_ _} hab ↦ Int.neg_le_neg hab
  exact hperm.symm.eq_of_pairwise' (sortedLabels_pairwise (-h)) hpair

/-- Negating a labeling negates its median: `labelMedian (-h) = -labelMedian h`. -/
theorem labelMedian_neg [Fintype V] [Nonempty V] (h : V → ℤ) :
    labelMedian (-h) = -labelMedian h := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hlen : (sortedLabels h).length = Fintype.card V := sortedLabels_length h
  have hget : ∀ k : ℕ, (hk : k < Fintype.card V) →
      (sortedLabels (-h))[k]'(by rw [sortedLabels_length]; exact hk) =
        -(sortedLabels h)[Fintype.card V - 1 - k]'(by omega) := by
    intro k hk
    simp only [sortedLabels_neg, List.getElem_reverse, List.length_map, hlen, List.getElem_map]
  simp only [labelMedian]
  split_ifs with hodd
  · have hk : Fintype.card V / 2 < Fintype.card V := Nat.div_lt_self hn (by decide)
    have hidx : Fintype.card V - 1 - Fintype.card V / 2 = Fintype.card V / 2 := by omega
    have h1 := getElem!_pos (sortedLabels (-h)) (Fintype.card V / 2)
      (by rw [sortedLabels_length]; exact hk)
    have h2 := getElem!_pos (sortedLabels h) (Fintype.card V / 2) (by omega)
    rw [h1, h2, hget (Fintype.card V / 2) hk]
    simp only [hidx, Int.cast_neg]
  · have hk1 : Fintype.card V / 2 - 1 < Fintype.card V := by omega
    have hk2 : Fintype.card V / 2 < Fintype.card V := Nat.div_lt_self hn (by decide)
    have hidx1 : Fintype.card V - 1 - (Fintype.card V / 2 - 1) = Fintype.card V / 2 := by omega
    have hidx2 : Fintype.card V - 1 - Fintype.card V / 2 = Fintype.card V / 2 - 1 := by omega
    have h1 := getElem!_pos (sortedLabels (-h)) (Fintype.card V / 2 - 1)
      (by rw [sortedLabels_length]; exact hk1)
    have h2 := getElem!_pos (sortedLabels (-h)) (Fintype.card V / 2)
      (by rw [sortedLabels_length]; exact hk2)
    have h3 := getElem!_pos (sortedLabels h) (Fintype.card V / 2 - 1) (by omega)
    have h4 := getElem!_pos (sortedLabels h) (Fintype.card V / 2) (by omega)
    rw [h1, h2, h3, h4, hget (Fintype.card V / 2 - 1) hk1, hget (Fintype.card V / 2) hk2]
    simp only [hidx1, hidx2, Int.cast_neg]
    ring

private lemma two_mul_labelMedian_eq_intCast [Fintype V] (h : V → ℤ) :
    ∃ z : ℤ, 2 * labelMedian h = (z : ℚ) := by
  simp only [labelMedian]
  split_ifs
  · refine ⟨2 * (sortedLabels h)[Fintype.card V / 2]!, ?_⟩
    push_cast; ring
  · refine ⟨(sortedLabels h)[Fintype.card V / 2 - 1]! + (sortedLabels h)[Fintype.card V / 2]!, ?_⟩
    push_cast; ring

/-- Minimizer characterization (`lem:minimizer`): an integer $k$ minimizes $\Phi(k) = \|h + k\|_1$
if and only if $-k \in [M - 1/2, M + 1/2]$. -/
theorem isGlobalMinShiftNorm_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {h : V → ℤ} (hh : IsLabeling T h) (k : ℤ) :
    (∀ m : ℤ, shiftNorm h k ≤ shiftNorm h m) ↔
      labelMedian h - 1 / 2 ≤ -(k : ℚ) ∧
        -(k : ℚ) ≤ labelMedian h + 1 / 2 := by
  let _ := hT.connected.nonempty
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hlen : (sortedLabels h).length = Fintype.card V := sortedLabels_length h
  rw [isGlobalMinShiftNorm_iff_forwardDiff, forwardDiff_eq, forwardDiff_eq]
  have hneg : -(k - 1) = -k + 1 := by ring
  rw [hneg]
  simp only [labelMedian]
  split_ifs with hodd
  · have hm : Fintype.card V / 2 < Fintype.card V := Nat.div_lt_self hn (by decide)
    have hget := getElem!_pos (sortedLabels h) (Fintype.card V / 2) (by omega)
    rw [hget]
    set a := (sortedLabels h)[Fintype.card V / 2]'(by omega)
    have hge1 : Fintype.card V - Fintype.card V / 2 ≤ countGe h (-k) ↔ -k ≤ a :=
      sub_le_countGe_iff_le_sortedLabels_getElem h (by omega) (-k)
    have hge2 : Fintype.card V - Fintype.card V / 2 ≤ countGe h (-k + 1) ↔ -k + 1 ≤ a :=
      sub_le_countGe_iff_le_sortedLabels_getElem h (by omega) (-k + 1)
    have hsub : Fintype.card V - Fintype.card V / 2 = Fintype.card V / 2 + 1 := by omega
    rw [hsub] at hge1 hge2
    have hleft : 2 * (countGe h (-k + 1) : ℤ) - (Fintype.card V : ℤ) ≤ 0 ↔ a ≤ -k := by
      have : 2 * (countGe h (-k + 1) : ℤ) - (Fintype.card V : ℤ) ≤ 0 ↔
          ¬ (Fintype.card V / 2 + 1 ≤ countGe h (-k + 1)) := by omega
      rw [this, hge2]; omega
    have hright : 0 ≤ 2 * (countGe h (-k) : ℤ) - (Fintype.card V : ℤ) ↔ -k ≤ a := by
      have : 0 ≤ 2 * (countGe h (-k) : ℤ) - (Fintype.card V : ℤ) ↔
          Fintype.card V / 2 + 1 ≤ countGe h (-k) := by omega
      rw [this, hge1]
    rw [hleft, hright]
    constructor
    · rintro ⟨h1, h2⟩
      have heq : (-k : ℤ) = a := le_antisymm h2 h1
      have heqq : -(k : ℚ) = (a : ℚ) := by exact_mod_cast heq
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have h1' : (a : ℚ) - 1 < -(k : ℚ) := by linarith
      have h2' : -(k : ℚ) < (a : ℚ) + 1 := by linarith
      have h1z : a - 1 < -k := by exact_mod_cast h1'
      have h2z : -k < a + 1 := by exact_mod_cast h2'
      exact ⟨by omega, by omega⟩
  · have hm1 : Fintype.card V / 2 - 1 < Fintype.card V := by omega
    have hm2 : Fintype.card V / 2 < Fintype.card V := Nat.div_lt_self hn (by decide)
    have hget1 := getElem!_pos (sortedLabels h) (Fintype.card V / 2 - 1) (by omega)
    have hget2 := getElem!_pos (sortedLabels h) (Fintype.card V / 2) (by omega)
    rw [hget1, hget2]
    set a := (sortedLabels h)[Fintype.card V / 2 - 1]'(by omega)
    set b := (sortedLabels h)[Fintype.card V / 2]'(by omega)
    have hge1 : Fintype.card V - Fintype.card V / 2 ≤ countGe h (-k) ↔ -k ≤ b :=
      sub_le_countGe_iff_le_sortedLabels_getElem h (by omega) (-k)
    have hge2 : Fintype.card V - (Fintype.card V / 2 - 1) ≤ countGe h (-k + 1) ↔ -k + 1 ≤ a :=
      sub_le_countGe_iff_le_sortedLabels_getElem h (by omega) (-k + 1)
    have hsub1 : Fintype.card V - Fintype.card V / 2 = Fintype.card V / 2 := by omega
    have hsub2 : Fintype.card V - (Fintype.card V / 2 - 1) = Fintype.card V / 2 + 1 := by omega
    rw [hsub1] at hge1
    rw [hsub2] at hge2
    have hleft : 2 * (countGe h (-k + 1) : ℤ) - (Fintype.card V : ℤ) ≤ 0 ↔ a ≤ -k := by
      have : 2 * (countGe h (-k + 1) : ℤ) - (Fintype.card V : ℤ) ≤ 0 ↔
          ¬ (Fintype.card V / 2 + 1 ≤ countGe h (-k + 1)) := by omega
      rw [this, hge2]; omega
    have hright : 0 ≤ 2 * (countGe h (-k) : ℤ) - (Fintype.card V : ℤ) ↔ -k ≤ b := by
      have : 0 ≤ 2 * (countGe h (-k) : ℤ) - (Fintype.card V : ℤ) ↔
          Fintype.card V / 2 ≤ countGe h (-k) := by omega
      rw [this, hge1]
    rw [hleft, hright]
    have hab1 : a ≤ b := sortedLabels_monotone h (by omega) (by omega)
    have hab2 : b ≤ a + 1 := by
      have hidx : Fintype.card V / 2 - 1 + 1 = Fintype.card V / 2 := by omega
      have hs := sortedLabels_getElem_succ_le hT.connected hh (i := Fintype.card V / 2 - 1)
        (by omega)
      simpa only [hidx] using hs
    have hcases : b = a ∨ b = a + 1 := by omega
    rcases hcases with hba | hba
    · rw [hba]
      constructor
      · rintro ⟨h1, h2⟩
        have heq : (-k : ℤ) = a := le_antisymm h2 h1
        have heqq : -(k : ℚ) = (a : ℚ) := by exact_mod_cast heq
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        have h1' : (a : ℚ) - 1 < -(k : ℚ) := by linarith
        have h2' : -(k : ℚ) < (a : ℚ) + 1 := by linarith
        have h1z : a - 1 < -k := by exact_mod_cast h1'
        have h2z : -k < a + 1 := by exact_mod_cast h2'
        exact ⟨by omega, by omega⟩
    · rw [hba]
      have hcast : ((a + 1 : ℤ) : ℚ) = (a : ℚ) + 1 := by push_cast; ring
      rw [hcast]
      constructor
      · rintro ⟨h1, h2⟩
        have h1q : (a : ℚ) ≤ -(k : ℚ) := by exact_mod_cast h1
        have h2q : -(k : ℚ) ≤ (a : ℚ) + 1 := by exact_mod_cast h2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        have h1q : (a : ℚ) ≤ -(k : ℚ) := by linarith
        have h2q : -(k : ℚ) ≤ (a : ℚ) + 1 := by linarith
        exact ⟨by exact_mod_cast h1q, by exact_mod_cast h2q⟩

/-- Corollary of `lem:minimizer`: if $|M| < 1$, then $0$ is a global minimizer of $\Phi(m)$. -/
theorem zero_isGlobalMinShiftNorm_of_abs_labelMedian_lt_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {h : V → ℤ} (hh : IsLabeling T h)
    (hM : |labelMedian h| < 1) :
    ∀ m : ℤ, l1Norm h ≤ shiftNorm h m := by
  let _ := hT.connected.nonempty
  rcases abs_lt.mp hM with ⟨hM1, hM2⟩
  obtain ⟨z, hz⟩ := two_mul_labelMedian_eq_intCast h
  have hz_gt : (-2 : ℤ) < z := by
    have : ((-2 : ℤ) : ℚ) < (z : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hz_lt : z < 2 := by
    have : (z : ℚ) < (2 : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hz_ge : (-1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (show (-1 : ℤ) ≤ z by omega)
  have hz_le : (z : ℚ) ≤ 1 := by exact_mod_cast (show z ≤ 1 by omega)
  have h0 := (isGlobalMinShiftNorm_iff hT hh 0).mpr
    (by simp only [Int.cast_zero, neg_zero]; exact ⟨by linarith, by linarith⟩)
  simpa using h0

end MedianAndContiguity

section MedianControl

/-- A labeling $h$ of $G$ is a maximum balanced labeling if $h$ is balanced and
$\|h'\|_1 \le \|h\|_1$ for every balanced labeling $h'$ of $G$. -/
def IsMaxBalanced [Fintype V] (G : SimpleGraph V) (h : V → ℤ) : Prop :=
  IsBalanced G h ∧ ∀ h' : V → ℤ, IsBalanced G h' → l1Norm h' ≤ l1Norm h

lemma isMaxBalanced_iff [Fintype V] {G : SimpleGraph V} {h : V → ℤ} :
    IsMaxBalanced G h ↔
      IsBalanced G h ∧ ∀ h' : V → ℤ, IsBalanced G h' → l1Norm h' ≤ l1Norm h :=
  Iff.rfl

lemma IsMaxBalanced.isBalanced [Fintype V] {G : SimpleGraph V} {h : V → ℤ}
    (hh : IsMaxBalanced G h) : IsBalanced G h :=
  hh.1

lemma IsMaxBalanced.neg [Fintype V] {G : SimpleGraph V} {h : V → ℤ}
    (hh : IsMaxBalanced G h) : IsMaxBalanced G (-h) := by
  refine ⟨hh.1.neg, fun h' hh' ↦ ?_⟩
  rw [l1Norm_neg]
  exact hh.2 h' hh'

private lemma labelMedian_le_two_of_isBalanced [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {h : V → ℤ} (hb : IsBalanced T h) :
    labelMedian h ≤ 2 := by
  let _ := hT.connected.nonempty
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hlen : (sortedLabels h).length = Fintype.card V := sortedLabels_length h
  have hbal : (l1Norm h : ℤ) - (shiftNorm h (-3) : ℤ) ≤ 0 := by
    have hle := hb.2 (-1)
    have hshift : l1Norm (fun v ↦ h v + 3 * (-1)) = shiftNorm h (-3) := by
      simp [shiftNorm, mul_comm]
    rw [hshift] at hle
    have := Int.ofNat_le.mpr hle
    linarith
  rw [natCast_l1Norm_sub_shiftNorm_neg_three] at hbal
  have ha1 : (0 : ℤ) ≤ labelMultiplicity h 1 := Int.natCast_nonneg _
  have ha2 : (0 : ℤ) ≤ labelMultiplicity h 2 := Int.natCast_nonneg _
  simp only [labelMedian]
  split_ifs with hodd
  · have hm : Fintype.card V / 2 < Fintype.card V := Nat.div_lt_self hn (by decide)
    rw [getElem!_pos (sortedLabels h) (Fintype.card V / 2) (by omega)]
    have hge : countGe h 3 < Fintype.card V - Fintype.card V / 2 := by omega
    have hlt : ¬ (3 ≤ (sortedLabels h)[Fintype.card V / 2]'(by omega)) := by
      rw [← sub_le_countGe_iff_le_sortedLabels_getElem h (by omega) 3]
      omega
    have hle2 : ((sortedLabels h)[Fintype.card V / 2]'(by omega) : ℚ) ≤ 2 := by
      exact_mod_cast (show (sortedLabels h)[Fintype.card V / 2]'(by omega) ≤ 2 by omega)
    exact hle2
  · have hm1 : Fintype.card V / 2 - 1 < Fintype.card V := by omega
    have hm2 : Fintype.card V / 2 < Fintype.card V := Nat.div_lt_self hn (by decide)
    rw [getElem!_pos (sortedLabels h) (Fintype.card V / 2 - 1) (by omega),
      getElem!_pos (sortedLabels h) (Fintype.card V / 2) (by omega)]
    set a := (sortedLabels h)[Fintype.card V / 2 - 1]'(by omega)
    set b := (sortedLabels h)[Fintype.card V / 2]'(by omega)
    have hab : a ≤ b := sortedLabels_monotone h (by omega) (by omega)
    by_cases hb2 : b ≤ 2
    · have haq : (a : ℚ) ≤ 2 := by exact_mod_cast (le_trans hab hb2)
      have hbq : (b : ℚ) ≤ 2 := by exact_mod_cast hb2
      linarith
    · exfalso
      have hb3 : 3 ≤ b := by omega
      have hge3 : Fintype.card V - Fintype.card V / 2 ≤ countGe h 3 :=
        (sub_le_countGe_iff_le_sortedLabels_getElem h (by omega) 3).mpr hb3
      have ha2_zero : labelMultiplicity h 2 = 0 := by omega
      have hge3_lt : countGe h 3 < Fintype.card V - (Fintype.card V / 2 - 1) := by omega
      have ha_not_ge3 : ¬ (3 ≤ a) := by
        rw [← sub_le_countGe_iff_le_sortedLabels_getElem h (by omega) 3]
        omega
      have ha_ne2 : a ≠ 2 := by
        intro ha2_eq
        have hamem : (2 : ℤ) ∈ sortedLabels h := ha2_eq ▸ List.getElem_mem _
        obtain ⟨v, hv⟩ := (mem_sortedLabels_iff h 2).mp hamem
        have hpos : 0 < labelMultiplicity h 2 :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
        omega
      have hb_step : b ≤ a + 1 := by
        have hidx : Fintype.card V / 2 - 1 + 1 = Fintype.card V / 2 := by omega
        have hs := sortedLabels_getElem_succ_le hT.connected hb.isLabeling
          (i := Fintype.card V / 2 - 1) (by omega)
        simpa only [hidx] using hs
      omega

private lemma shiftNorm_sub_three_lt_of_lt_shiftNorm [Fintype V] {T : SimpleGraph V}
    {h : V → ℤ} (hh : IsMaxBalanced T h) {k u v : ℤ}
    (hmin0 : ∀ m : ℤ, l1Norm h ≤ shiftNorm h m)
    (hu : u < 0) (hv : 0 < v) (hku : k - 3 ≤ u) (hvk : v ≤ k)
    (hgt : l1Norm h < shiftNorm h k) :
    shiftNorm h (k - 3) < shiftNorm h k := by
  have hnotbal : ¬ IsBalanced T (fun w ↦ h w + k) := by
    intro hbal
    have hle := hh.2 (fun w ↦ h w + k) hbal
    change shiftNorm h k ≤ l1Norm h at hle
    omega
  rw [isBalanced_iff_le_sub_three_and_add_three] at hnotbal
  have h1 : (fun w ↦ h w + k - 3) = (fun w ↦ h w + (k - 3)) := by ext w; ring
  have h2 : (fun w ↦ h w + k + 3) = (fun w ↦ h w + (k + 3)) := by ext w; ring
  rw [h1, h2] at hnotbal
  change ¬ (IsLabeling T (fun w ↦ h w + k) ∧
    shiftNorm h k ≤ shiftNorm h (k - 3) ∧ shiftNorm h k ≤ shiftNorm h (k + 3)) at hnotbal
  have hl : IsLabeling T (fun w ↦ h w + k) := hh.1.isLabeling.add_const k
  have hlat := lattice_min_attained_at_adjacent (fun m ↦ (shiftNorm h m : ℤ))
    (fun m ↦ Int.ofNat_le.mpr (by simpa using hmin0 m))
    (fun a b hab ↦ forwardDiff_mono h a b hab) hu hv
  have hge_u : shiftNorm h u ≤ shiftNorm h (k - 3) := Int.ofNat_le.mp (hlat.1 (k - 3) hku)
  have hge_k : shiftNorm h v ≤ shiftNorm h k := Int.ofNat_le.mp (hlat.2 k hvk)
  have hge_v : shiftNorm h v ≤ shiftNorm h (k + 3) :=
    Int.ofNat_le.mp (hlat.2 (k + 3) (by omega))
  have h0v : shiftNorm h 0 ≤ shiftNorm h v := by simpa using hmin0 v
  rw [← shiftNorm_zero] at hgt
  have hlt_either : shiftNorm h (k - 3) < shiftNorm h k ∨ shiftNorm h (k + 3) < shiftNorm h k := by
    by_contra hneither
    exact hnotbal ⟨hl, by omega, by omega⟩
  have hnot_add : ¬ (shiftNorm h (k + 3) < shiftNorm h k) := by
    intro hadd
    have hlat2 := lattice_min_attained_at_adjacent (fun m ↦ (shiftNorm h m : ℤ))
      (fun m ↦ Int.ofNat_le.mpr (by simpa using hmin0 m))
      (fun a b hab ↦ forwardDiff_mono h a b hab) hu hv
    have hk_le_k3 : shiftNorm h k ≤ shiftNorm h (k + 3) := by
      have hnonneg : ∀ d : ℕ, shiftNorm h k ≤ shiftNorm h (k + (d : ℤ)) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have hm := forwardDiff_mono h 0 (k + (d : ℤ)) (by linarith [Int.natCast_nonneg d])
          have hd0 : 0 ≤ (shiftNorm h 1 : ℤ) - (shiftNorm h 0 : ℤ) := by
            have h1 := Int.ofNat_le.mpr (hmin0 1)
            rw [← shiftNorm_zero] at h1
            omega
          have hadd1 : k + ((d + 1 : ℕ) : ℤ) = k + (d : ℤ) + 1 := by push_cast; ring
          simp only [forwardDiff, zero_add] at hm
          rw [hadd1]
          omega
      simpa using hnonneg 3
    omega
  omega

private lemma shiftNorm_add_three_lt_of_lt_shiftNorm [Fintype V] {T : SimpleGraph V}
    {h : V → ℤ} (hh : IsMaxBalanced T h) {k u v : ℤ}
    (hmin0 : ∀ m : ℤ, l1Norm h ≤ shiftNorm h m)
    (hu : u < 0) (hv : 0 < v) (hku : k ≤ u) (hkv : v ≤ k + 3)
    (hgt : l1Norm h < shiftNorm h k) :
    shiftNorm h (k + 3) < shiftNorm h k := by
  have hnotbal : ¬ IsBalanced T (fun w ↦ h w + k) := by
    intro hbal
    have hle := hh.2 (fun w ↦ h w + k) hbal
    change shiftNorm h k ≤ l1Norm h at hle
    omega
  rw [isBalanced_iff_le_sub_three_and_add_three] at hnotbal
  have h1 : (fun w ↦ h w + k - 3) = (fun w ↦ h w + (k - 3)) := by ext w; ring
  have h2 : (fun w ↦ h w + k + 3) = (fun w ↦ h w + (k + 3)) := by ext w; ring
  rw [h1, h2] at hnotbal
  change ¬ (IsLabeling T (fun w ↦ h w + k) ∧
    shiftNorm h k ≤ shiftNorm h (k - 3) ∧ shiftNorm h k ≤ shiftNorm h (k + 3)) at hnotbal
  have hl : IsLabeling T (fun w ↦ h w + k) := hh.1.isLabeling.add_const k
  have hlat := lattice_min_attained_at_adjacent (fun m ↦ (shiftNorm h m : ℤ))
    (fun m ↦ Int.ofNat_le.mpr (by simpa using hmin0 m))
    (fun a b hab ↦ forwardDiff_mono h a b hab) hu hv
  have hge_u : shiftNorm h u ≤ shiftNorm h (k - 3) :=
    Int.ofNat_le.mp (hlat.1 (k - 3) (by omega))
  have hge_v : shiftNorm h v ≤ shiftNorm h (k + 3) := Int.ofNat_le.mp (hlat.2 (k + 3) hkv)
  rw [← shiftNorm_zero] at hgt
  have hlt_either : shiftNorm h (k - 3) < shiftNorm h k ∨ shiftNorm h (k + 3) < shiftNorm h k := by
    by_contra hneither
    exact hnotbal ⟨hl, by omega, by omega⟩
  have hnot_sub : ¬ (shiftNorm h (k - 3) < shiftNorm h k) := by
    have hnonpos : ∀ d : ℕ, shiftNorm h k ≤ shiftNorm h (k - (d : ℤ)) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hm := forwardDiff_mono h (k - (d : ℤ) - 1) (-1) (by linarith [Int.natCast_nonneg d])
        have hdm1 : (shiftNorm h 0 : ℤ) - (shiftNorm h (-1) : ℤ) ≤ 0 := by
          have hm1 := Int.ofNat_le.mpr (hmin0 (-1))
          rw [← shiftNorm_zero] at hm1
          omega
        have heq1 : k - (d : ℤ) - 1 + 1 = k - (d : ℤ) := by ring
        have hsub1 : k - ((d + 1 : ℕ) : ℤ) = k - (d : ℤ) - 1 := by push_cast; ring
        simp only [forwardDiff, heq1, neg_add_cancel] at hm
        rw [hsub1]
        omega
    have hk_le_km3 : shiftNorm h k ≤ shiftNorm h (k - 3) := by simpa using hnonpos 3
    omega
  omega

private lemma not_isMaxBalanced_flat_left [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {h : V → ℤ} (hh : IsMaxBalanced T h)
    (hmin0 : ∀ m : ℤ, l1Norm h ≤ shiftNorm h m)
    (hd_neg1 : forwardDiff h (-1) = 0)
    (hd_zero : 0 ≤ forwardDiff h 0) : False := by
  let _ := hT.connected.nonempty
  have hn : 0 < Fintype.card V := Fintype.card_pos
  rw [forwardDiff_eq] at hd_neg1
  simp only [neg_neg] at hd_neg1
  have hge1_pos : 0 < countGe h 1 := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hge1_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  by_cases hd0_eq : forwardDiff h 0 = 0
  · rw [forwardDiff_eq, neg_zero, countGe_eq_labelMultiplicity_add_countGe_succ] at hd0_eq
    simp only [zero_add] at hd0_eq
    have ha0 : labelMultiplicity h 0 = 0 := by omega
    have hlt_card : countGe h 1 < Fintype.card V := by omega
    obtain ⟨u, hu⟩ : ∃ u : V, ¬ 1 ≤ h u := by
      by_contra hall
      push Not at hall
      have huniv : (Finset.univ.filter fun v ↦ 1 ≤ h v) = Finset.univ := by
        ext v; simp [hall v]
      have : countGe h 1 = Fintype.card V := by simp [countGe, huniv]
      omega
    obtain ⟨v, hv⟩ := mem_Icc_min_max_of_isLabeling hT.connected hh.1.isLabeling
      (show h u ≤ 0 by omega) (show (0 : ℤ) ≤ h w by omega)
    have hpos0 : 0 < labelMultiplicity h 0 :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    omega
  · have hd0_pos : 0 < forwardDiff h 0 := by omega
    have hgt1 : l1Norm h < shiftNorm h 1 := by
      have : 0 < (shiftNorm h 1 : ℤ) - (shiftNorm h 0 : ℤ) := hd0_pos
      rw [shiftNorm_zero] at this
      omega
    have h_m2_lt_1 : shiftNorm h (-2) < shiftNorm h 1 := by
      simpa using shiftNorm_sub_three_lt_of_lt_shiftNorm hh hmin0
        (u := -2) (v := 1) (by omega) (by omega) (by omega) (by omega) hgt1
    have hd0_copy := hd0_pos
    rw [forwardDiff_eq, neg_zero, countGe_eq_labelMultiplicity_add_countGe_succ] at hd0_copy
    simp only [zero_add] at hd0_copy
    have ha0_pos : 0 < labelMultiplicity h 0 := by omega
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp ha0_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu0
    obtain ⟨v1, hv1⟩ := mem_Icc_min_max_of_isLabeling hT.connected hh.1.isLabeling
      (show h u0 ≤ 1 by omega) hw
    have ha1_pos : 0 < labelMultiplicity h 1 :=
      Finset.card_pos.mpr ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hv1⟩⟩
    have hd_m2 : forwardDiff h (-2) < 0 := by
      rw [forwardDiff_eq]
      have hneg2 : -(-2 : ℤ) = 2 := by ring
      rw [hneg2]
      have hge12 := countGe_eq_labelMultiplicity_add_countGe_succ h 1
      norm_num at hge12
      omega
    have hgt_m2 : l1Norm h < shiftNorm h (-2) := by
      have hstep : (shiftNorm h (-1) : ℤ) < (shiftNorm h (-2) : ℤ) := by
        have : (shiftNorm h (-2 + 1) : ℤ) - (shiftNorm h (-2) : ℤ) < 0 := hd_m2
        simpa using this
      have hmin_m1 := hmin0 (-1)
      omega
    have h_1_lt_m2 : shiftNorm h 1 < shiftNorm h (-2) := by
      simpa using shiftNorm_add_three_lt_of_lt_shiftNorm hh hmin0
        (u := -2) (v := 1) (by omega) (by omega) (by omega) (by omega) hgt_m2
    omega

private lemma not_isMaxBalanced_of_abs_labelMedian_lt_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {h : V → ℤ} (hh : IsMaxBalanced T h)
    (hM : |labelMedian h| < 1) : False := by
  let _ := hT.connected.nonempty
  have hmin0 := zero_isGlobalMinShiftNorm_of_abs_labelMedian_lt_one hT hh.1.isLabeling hM
  have hmin0' : ∀ m : ℤ, shiftNorm h 0 ≤ shiftNorm h m := by simpa using hmin0
  obtain ⟨hd_neg1, hd_zero⟩ := (isGlobalMinShiftNorm_iff_forwardDiff h 0).mp hmin0'
  simp only [zero_sub] at hd_neg1
  by_cases hstrict : forwardDiff h (-1) < 0 ∧ 0 < forwardDiff h 0
  · have hgt1 : l1Norm h < shiftNorm h 1 := by
      have : 0 < (shiftNorm h 1 : ℤ) - (shiftNorm h 0 : ℤ) := hstrict.2
      rw [shiftNorm_zero] at this
      omega
    have hgt_m1 : l1Norm h < shiftNorm h (-1) := by
      have : (shiftNorm h (-1 + 1) : ℤ) - (shiftNorm h (-1) : ℤ) < 0 := hstrict.1
      simp only [neg_add_cancel, shiftNorm_zero] at this
      omega
    have h1 : shiftNorm h (-2) < shiftNorm h 1 := by
      simpa using shiftNorm_sub_three_lt_of_lt_shiftNorm hh hmin0
        (u := -2) (v := 1) (by omega) (by omega) (by omega) (by omega) hgt1
    have h2 : shiftNorm h 2 < shiftNorm h (-1) := by
      simpa using shiftNorm_add_three_lt_of_lt_shiftNorm hh hmin0
        (u := -1) (v := 2) (by omega) (by omega) (by omega) (by omega) hgt_m1
    have hmono := forwardDiff_mono h (-2) 1 (by omega)
    have h11 : (1 : ℤ) + 1 = 2 := by ring
    have hm21 : (-2 : ℤ) + 1 = -1 := by ring
    simp only [forwardDiff, h11, hm21] at hmono
    omega
  · have hflat : forwardDiff h (-1) = 0 ∨ forwardDiff h 0 = 0 := by omega
    rcases hflat with hd1 | hd0
    · exact not_isMaxBalanced_flat_left hT hh hmin0 hd1 hd_zero
    · have hM_neg : |labelMedian (-h)| < 1 := by rwa [labelMedian_neg, abs_neg]
      have hmin0_neg := zero_isGlobalMinShiftNorm_of_abs_labelMedian_lt_one hT
        hh.neg.1.isLabeling hM_neg
      have hd1_neg : forwardDiff (-h) (-1) = 0 := by rw [forwardDiff_neg_neg_one, hd0, neg_zero]
      have hd0_neg : 0 ≤ forwardDiff (-h) 0 := by rw [forwardDiff_neg_zero]; omega
      exact not_isMaxBalanced_flat_left hT hh.neg hmin0_neg hd1_neg hd0_neg

/-- Non-negative median control (`lem:median-control`): if $h$ is a maximum-norm balanced
labeling of a tree $T$ with median $M \ge 0$, then $M \in \{1, 3/2, 2\}$. -/
theorem labelMedian_mem_of_nonneg_of_isMaxBalanced [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {h : V → ℤ} (hh : IsMaxBalanced T h)
    (hM : 0 ≤ labelMedian h) :
    labelMedian h ∈ ({1, 3 / 2, 2} : Set ℚ) := by
  let _ := hT.connected.nonempty
  have hle2 : labelMedian h ≤ 2 := labelMedian_le_two_of_isBalanced hT hh.1
  have hge1 : 1 ≤ labelMedian h := by
    by_contra hlt1
    have habs : |labelMedian h| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact not_isMaxBalanced_of_abs_labelMedian_lt_one hT hh habs
  obtain ⟨z, hz⟩ := two_mul_labelMedian_eq_intCast h
  have hz_ge : 2 ≤ z := by
    have : (2 : ℚ) ≤ (z : ℚ) := by linarith
    exact_mod_cast this
  have hz_le : z ≤ 4 := by
    have : (z : ℚ) ≤ 4 := by linarith
    exact_mod_cast this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  interval_cases z <;> norm_num at hz
  · left; linarith
  · right; left; linarith
  · right; right; linarith

/-- Median control (`lem:median-control`): if $h$ is a maximum-norm balanced labeling of a tree
$T$, then $|M| \in \{1, 3/2, 2\}$. -/
theorem abs_labelMedian_mem_of_isMaxBalanced [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {h : V → ℤ} (hh : IsMaxBalanced T h) :
    |labelMedian h| ∈ ({1, 3 / 2, 2} : Set ℚ) := by
  let _ := hT.connected.nonempty
  rcases le_total 0 (labelMedian h) with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg]
    exact labelMedian_mem_of_nonneg_of_isMaxBalanced hT hh hnonneg
  · rw [abs_of_nonpos hnonpos, ← labelMedian_neg]
    exact labelMedian_mem_of_nonneg_of_isMaxBalanced hT hh.neg
      (by rw [labelMedian_neg]; linarith)

end MedianControl

end Papers.arxiv_2512_03789
