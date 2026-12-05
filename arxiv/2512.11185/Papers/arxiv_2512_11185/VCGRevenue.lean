module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Yankovskiy, "Positional
   queuetions", arXiv:2512.11185 (v1), https://arxiv.org/abs/2512.11185. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11185.VCGQueuetion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# VCG Positional Queuetions: Equilibria Ordering and Maximum Organizer Revenue

This module formalizes Theorems 1 and 2 in Section 4 of Vladimir Yankovskiy,
*"Positional queuetions"* (`arXiv:2512.11185v1`,
`main.tex`, lines 145–169):

- **Theorem 1 — Distance-2 monotonicity in VCG Nash equilibria (`main.tex:145-151`)**:
  - In any VCG Nash equilibrium (equivalently, any `GameTheory.IsNashEquilibrium` of
    `(vcgMechanism t).inducedGame v` when $t_i > 0$), $v_{\sigma(i)} \ge v_{\sigma(j)}$ for all
    slots $j > i + 1$ (`timeValueRatio_ge_of_isVCGNashEquilibrium`,
    `timeValueRatio_ge_of_isNashEquilibrium_vcgMechanism`).
  - Conversely, this distance-2 monotonicity condition is also sufficient for a fixed queue order
    $\sigma$ to admit a VCG Nash equilibrium (`exists_isVCGNashEquilibrium_iff_dist2_antitone`),
    realized by the prefix-minimum extremal bid profile `vcgPrefixMinBid`.
- **Theorem 2 — Maximum organizer revenue in VCG Nash equilibrium (`main.tex:155-169`)**:
  - For any fixed queue order $\sigma$ satisfying distance-2 monotonicity, `vcgPrefixMinBid v σ`
    maximizes organizer revenue across all VCG Nash equilibria with queue order $\sigma$, achieving
    `vcgFixedPermMaxRevenue t v σ` (`vcgRevenue_le_vcgFixedPermMaxRevenue_of_isVCGNashEquilibrium`).
  - When $v \circ \sigma$ is non-increasing (`Antitone (v ∘ σ)`), `vcgPrefixMinBid` simplifies on
    all revenue-bearing slots $k > 0$ to $b_{\sigma(k)} = v_{\sigma(k-1)}$ (`vcgMaxBid`,
    `main.tex:164`), achieving `vcgMaxRevenue t v σ`
    $= \sum_i \sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j-1)}$
    (`isVCGNashEquilibrium_vcgMaxBid_and_vcgRevenue_le`).
  - Compiling counterexamples to the unshifted formula `vcgPrintedRevenue` in `main.tex:156, 168`
    (`exists_vcgNashEquilibrium_vcgRevenue_gt_vcgPrintedRevenue`), to the omission of
    `Antitone (v ∘ σ)` in `vcgMaxBid` (`exists_nonAntitone_vcgEquilibrium_not_vcgMaxBid`), and
    to reading Theorem 2 as a global maximum over all permutations $\sigma'$ rather than a fixed
    non-increasing $\sigma$ (`exists_vcgNashEquilibrium_nonSorted_revenue_gt_sortedMax`).

## Main declarations

- `Papers.«arxiv-2512.11185».timeValueRatio_ge_of_isVCGNashEquilibrium`,
  `Papers.«arxiv-2512.11185».timeValueRatio_ge_of_isNashEquilibrium_vcgMechanism`: Theorem 1
  (`main.tex:145-151`).
- `Papers.«arxiv-2512.11185».vcgPrevSlot`, `Papers.«arxiv-2512.11185».vcgPrefixMinBid`,
  `Papers.«arxiv-2512.11185».vcgFixedPermMaxRevenue`,
  `Papers.«arxiv-2512.11185».exists_isVCGNashEquilibrium_iff_dist2_antitone`,
  `Papers.«arxiv-2512.11185».vcgRevenue_le_vcgFixedPermMaxRevenue_of_isVCGNashEquilibrium`:
  general fixed-permutation existence and maximum VCG equilibrium revenue characterization.
- `Papers.«arxiv-2512.11185».vcgMaxBid`, `Papers.«arxiv-2512.11185».vcgMaxRevenue`,
  `Papers.«arxiv-2512.11185».isVCGNashEquilibrium_vcgMaxBid_and_vcgRevenue_le`: Theorem 2
  repaired maximal VCG equilibrium revenue for sorted $\sigma$ (`main.tex:155-169`).
- `Papers.«arxiv-2512.11185».vcgPrintedRevenue`,
  `Papers.«arxiv-2512.11185».exists_vcgNashEquilibrium_vcgRevenue_gt_vcgPrintedRevenue`,
  `Papers.«arxiv-2512.11185».exists_nonAntitone_vcgEquilibrium_not_vcgMaxBid`,
  `Papers.«arxiv-2512.11185».exists_vcgNashEquilibrium_nonSorted_revenue_gt_sortedMax`:
  truthful revenue comparison and compiling counterexamples for Theorem 2
  (`README.md#formalization-notes` Item 1).

## Source correspondence

- `main.tex`, lines 145–151 (Theorem 1 and proof):
  `timeValueRatio_ge_of_isVCGNashEquilibrium`,
  `timeValueRatio_ge_of_isNashEquilibrium_vcgMechanism`.
- `main.tex`, lines 155–169 (Theorem 2 and proof):
  `vcgPrevSlot`, `vcgPrefixMinBid`, `vcgFixedPermMaxRevenue`,
  `isVCGNashEquilibrium_vcgPrefixMinBid`, `exists_isVCGNashEquilibrium_iff_dist2_antitone`,
  `vcgRevenue_le_vcgFixedPermMaxRevenue_of_isVCGNashEquilibrium`, `vcgMaxBid`,
  `isVCGNashEquilibrium_vcgMaxBid`, `vcgMaxRevenue`, `vcgRevenue_vcgMaxBid`,
  `vcgFixedPermMaxRevenue_eq_vcgMaxRevenue_of_antitone`,
  `vcgRevenue_le_vcgMaxRevenue_of_isVCGNashEquilibrium`,
  `isVCGNashEquilibrium_vcgMaxBid_and_vcgRevenue_le`, `vcgPrintedRevenue`, `vcgRevenue_truthful`,
  `vcgPrintedRevenue_le_vcgMaxRevenue_of_antitone`,
  `exists_vcgNashEquilibrium_vcgRevenue_gt_vcgPrintedRevenue`,
  `exists_nonAntitone_vcgEquilibrium_not_vcgMaxBid`,
  `exists_vcgNashEquilibrium_nonSorted_revenue_gt_sortedMax`.
-/

public section

namespace Papers.arxiv_2512_11185

open Finset

variable {N : ℕ}

/-! ### Theorem 1: Distance-2 Monotonicity in VCG Nash Equilibria -/

/-- **Theorem 1 (`main.tex:145-151`)**: in any VCG Nash equilibrium $(b, \sigma)$ with positive
service times $t_i > 0$, we have $v_{\sigma(i)} \ge v_{\sigma(j)}$ for all slots $i, j$ with
$j > i + 1$, via the chain $v_{\sigma(i)} \ge b_{\sigma(i+1)} \ge b_{\sigma(j-1)} \ge
v_{\sigma(j)}$. -/
theorem timeValueRatio_ge_of_isVCGNashEquilibrium {t v b : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) (hne : IsVCGNashEquilibrium t v b σ) {i j : Fin N}
    (hij : i.1 + 1 < j.1) :
    v (σ j) ≤ v (σ i) := by
  obtain ⟨hanti, hlow, hhigh⟩ := (isVCGNashEquilibrium_iff_bid_bounds ht).mp hne
  have hi1_lt : i.1 + 1 < N := lt_trans hij j.2
  have hj1_lt : j.1 - 1 < N := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2
  let i1 : Fin N := ⟨i.1 + 1, hi1_lt⟩
  let j1 : Fin N := ⟨j.1 - 1, hj1_lt⟩
  have hi1_le_j1 : i1 ≤ j1 := Fin.le_def.mpr (by dsimp [i1, j1]; omega)
  have hj_adj : j1.1 + 1 = j.1 := by dsimp [j1]; omega
  have h1 : v (σ j) ≤ b (σ j1) := hlow j1 j hj_adj
  have h2 : b (σ j1) ≤ b (σ i1) := hanti hi1_le_j1
  have h3 : b (σ i1) ≤ v (σ i) := hhigh i i1 rfl
  exact h1.trans (h2.trans h3)

/-- **Theorem 1 (`main.tex:145-151`, mechanism-game form)**: in any strategic-form Nash equilibrium
`GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b` with positive service times
$t_i > 0$, the induced queue permutation $\sigma = \mathrm{Tuple.sortDesc}\, b$ satisfies
$v_{\sigma(j)} \le v_{\sigma(i)}$ for all $i.1 + 1 < j.1$. -/
theorem timeValueRatio_ge_of_isNashEquilibrium_vcgMechanism {t v b : Fin N → ℝ}
    (ht : ∀ i, 0 < t i) (hne : GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b)
    {i j : Fin N} (hij : i.1 + 1 < j.1) :
    v (Tuple.sortDesc b j) ≤ v (Tuple.sortDesc b i) :=
  timeValueRatio_ge_of_isVCGNashEquilibrium ht
    ((isNashEquilibrium_vcgMechanism_iff ht).mp hne) hij

/-! ### Slot Predecessor and General Fixed-Permutation Extremal VCG Bids -/

/-- Clamped slot predecessor on `Fin N`: sends slot $k$ with $k.1 > 0$ to $k - 1$ and slot $0$ to
$0$. -/
def vcgPrevSlot (k : Fin N) : Fin N :=
  ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩

/-- Definitional equality for `vcgPrevSlot`. -/
theorem vcgPrevSlot_def (k : Fin N) :
    vcgPrevSlot k = ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ := by
  rfl

/-- Underlying natural number value of `vcgPrevSlot k`. -/
@[simp]
theorem val_vcgPrevSlot (k : Fin N) : (vcgPrevSlot k).1 = k.1 - 1 := by
  rfl

/-- At slot $0$, `vcgPrevSlot 0 = 0`. -/
@[simp]
theorem vcgPrevSlot_zero [NeZero N] : vcgPrevSlot (0 : Fin N) = 0 := by
  ext
  simp

/-- For adjacent slots $k, k' \in \mathrm{Fin}\, N$ with $k.1 + 1 = k'.1$,
`vcgPrevSlot k' = k`. -/
theorem vcgPrevSlot_of_adj {k k' : Fin N} (hadj : k.1 + 1 = k'.1) :
    vcgPrevSlot k' = k := by
  ext
  simp only [val_vcgPrevSlot]
  omega

/-- `vcgPrevSlot k ≤ k` for every slot $k \in \mathrm{Fin}\, N$. -/
theorem vcgPrevSlot_le (k : Fin N) : vcgPrevSlot k ≤ k :=
  Fin.le_def.mpr (Nat.sub_le k.1 1)

/-- Sharp maximal VCG bid profile for any fixed queue order $\sigma \in S_N$:
- at every slot $k$ with $k.1 > 0$, $b^*_{\sigma(k)} = \min_{r < k} v_{\sigma(r)}$;
- at slot $0$, $b^*_{\sigma(0)} = \max(v_{\sigma(0)}, v_{\sigma(1)})$ when $1 < N$ (and
  $v_{\sigma(0)}$ when $N = 1$).

By Lemma 2, every VCG Nash equilibrium $(b, \sigma)$ satisfies $b_{\sigma(k)} \le b^*_{\sigma(k)}$
for all $k > 0$, and $b^*$ itself is a VCG Nash equilibrium whenever $\sigma$ satisfies Theorem 1's
distance-2 monotonicity condition. -/
noncomputable def vcgPrefixMinBid (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : Fin N → ℝ :=
  fun p ↦
    let k := σ.symm p
    if hk : 0 < k.1 then
      ({r : Fin N | r < k} : Finset (Fin N)).inf'
        ⟨⟨0, lt_trans hk k.2⟩, mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr hk⟩⟩
        (fun r ↦ v (σ r))
    else if h1 : 1 < N then
      max (v (σ ⟨0, lt_trans Nat.zero_lt_one h1⟩)) (v (σ ⟨1, h1⟩))
    else
      v (σ k)

/-- Definitional equality for `vcgPrefixMinBid`. -/
theorem vcgPrefixMinBid_def (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (p : Fin N) :
    vcgPrefixMinBid v σ p =
      let k := σ.symm p
      if hk : 0 < k.1 then
        ({r : Fin N | r < k} : Finset (Fin N)).inf'
          ⟨⟨0, lt_trans hk k.2⟩, mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr hk⟩⟩
          (fun r ↦ v (σ r))
      else if h1 : 1 < N then
        max (v (σ ⟨0, lt_trans Nat.zero_lt_one h1⟩)) (v (σ ⟨1, h1⟩))
      else
        v (σ k) := by
  rfl

/-- Evaluation of `vcgPrefixMinBid v σ` at a positive slot $k$ ($0 < k.1$). -/
theorem vcgPrefixMinBid_apply_pos (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    {k : Fin N} (hk : 0 < k.1) :
    vcgPrefixMinBid v σ (σ k) =
      ({r : Fin N | r < k} : Finset (Fin N)).inf'
        ⟨⟨0, lt_trans hk k.2⟩, mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr hk⟩⟩
        (fun r ↦ v (σ r)) := by
  rw [vcgPrefixMinBid_def]
  simp only [Equiv.symm_apply_apply, hk, ↓reduceDIte]

/-- Evaluation of `vcgPrefixMinBid v σ` at slot $0$ when $1 < N$. -/
theorem vcgPrefixMinBid_apply_zero_of_one_lt (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (h1 : 1 < N) :
    vcgPrefixMinBid v σ (σ ⟨0, lt_trans Nat.zero_lt_one h1⟩) =
      max (v (σ ⟨0, lt_trans Nat.zero_lt_one h1⟩)) (v (σ ⟨1, h1⟩)) := by
  rw [vcgPrefixMinBid_def]
  simp only [Equiv.symm_apply_apply, lt_irrefl, ↓reduceDIte, h1]

/-- For every positive slot $k$, `vcgPrefixMinBid v σ (σ k) ≤ v (σ r)` for all $r < k$. -/
theorem vcgPrefixMinBid_le_of_lt (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    {r k : Fin N} (hrk : r < k) :
    vcgPrefixMinBid v σ (σ k) ≤ v (σ r) := by
  have hk : 0 < k.1 := Nat.lt_of_le_of_lt (Nat.zero_le r.1) hrk
  rw [vcgPrefixMinBid_apply_pos v σ hk]
  exact Finset.inf'_le (fun m ↦ v (σ m)) (by simp [hrk])

/-- `vcgPrefixMinBid v σ ∘ σ` is unconditionally non-increasing (`Antitone`). -/
theorem antitone_vcgPrefixMinBid (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    Antitone (vcgPrefixMinBid v σ ∘ σ) := by
  intro k₁ k₂ hk
  simp only [Function.comp_apply]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact le_rfl
  · have hk₂ : 0 < k₂.1 := Nat.lt_of_le_of_lt (Nat.zero_le k₁.1) hlt
    by_cases hk₁ : 0 < k₁.1
    · rw [vcgPrefixMinBid_apply_pos v σ hk₁, vcgPrefixMinBid_apply_pos v σ hk₂]
      refine Finset.le_inf' _ _ fun r hr ↦ ?_
      have hrk₁ : r < k₁ := (mem_filter.mp hr).2
      exact Finset.inf'_le (fun m ↦ v (σ m)) (by simp [hrk₁.trans hlt])
    · have hk₁0 : k₁.1 = 0 := by omega
      have h1 : 1 < N := by have := hlt; have := k₂.2; omega
      have hk₁eq : k₁ = ⟨0, lt_trans Nat.zero_lt_one h1⟩ := Fin.ext hk₁0
      rw [hk₁eq, vcgPrefixMinBid_apply_zero_of_one_lt v σ h1]
      have h0lt : (⟨0, lt_trans Nat.zero_lt_one h1⟩ : Fin N) < k₂ := hk₁eq ▸ hlt
      exact (vcgPrefixMinBid_le_of_lt v σ h0lt).trans (le_max_left _ _)

/-- **Sufficiency of Theorem 1's distance-2 monotonicity**: whenever $t_i > 0$ and $\sigma$
satisfies $v_{\sigma(j)} \le v_{\sigma(i)}$ for all $i.1 + 1 < j.1$, the prefix-minimum bid
profile `vcgPrefixMinBid v σ` forms a VCG Nash equilibrium with queue order $\sigma$. -/
theorem isVCGNashEquilibrium_vcgPrefixMinBid {t v : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) (hdist2 : ∀ i j : Fin N, i.1 + 1 < j.1 → v (σ j) ≤ v (σ i)) :
    IsVCGNashEquilibrium t v (vcgPrefixMinBid v σ) σ := by
  rw [isVCGNashEquilibrium_iff_bid_bounds ht]
  refine ⟨antitone_vcgPrefixMinBid v σ, fun k k' hadj ↦ ?_, fun k k' hadj ↦ ?_⟩
  · by_cases hk : 0 < k.1
    · rw [vcgPrefixMinBid_apply_pos v σ hk]
      refine Finset.le_inf' _ _ fun r hr ↦ ?_
      have hrk : r < k := (mem_filter.mp hr).2
      exact hdist2 r k' (by have : r.1 < k.1 := hrk; omega)
    · have hk0 : k.1 = 0 := by omega
      have h1 : 1 < N := by have := k'.2; omega
      have hkeq : k = ⟨0, lt_trans Nat.zero_lt_one h1⟩ := Fin.ext hk0
      have hk'eq : k' = ⟨1, h1⟩ := Fin.ext (by change k'.1 = 1; omega)
      rw [hkeq, hk'eq, vcgPrefixMinBid_apply_zero_of_one_lt v σ h1]
      exact le_max_right _ _
  · exact vcgPrefixMinBid_le_of_lt v σ (Fin.lt_def.mpr (by omega))

/-- **Exact characterization of queue permutations admitting a VCG Nash equilibrium**: for
$t_i > 0$, a fixed permutation $\sigma \in S_N$ admits some VCG Nash equilibrium bid vector $b$ if
and only if $\sigma$ satisfies Theorem 1's distance-2 monotonicity condition
$\forall i\ j,\ i.1 + 1 < j.1 \to v_{\sigma(j)} \le v_{\sigma(i)}$. -/
theorem exists_isVCGNashEquilibrium_iff_dist2_antitone {t v : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (ht : ∀ i, 0 < t i) :
    (∃ b : Fin N → ℝ, IsVCGNashEquilibrium t v b σ) ↔
      ∀ i j : Fin N, i.1 + 1 < j.1 → v (σ j) ≤ v (σ i) :=
  ⟨fun ⟨_, hne⟩ _ _ hij ↦ timeValueRatio_ge_of_isVCGNashEquilibrium ht hne hij,
   fun hdist2 ↦ ⟨vcgPrefixMinBid v σ, isVCGNashEquilibrium_vcgPrefixMinBid ht hdist2⟩⟩

/-- Maximum VCG organizer revenue achievable for a fixed queue order $\sigma \in S_N$, namely the
VCG revenue at `vcgPrefixMinBid v σ`. -/
noncomputable def vcgFixedPermMaxRevenue (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  vcgRevenue t (vcgPrefixMinBid v σ) σ

/-- Definitional equality for `vcgFixedPermMaxRevenue`. -/
theorem vcgFixedPermMaxRevenue_def (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    vcgFixedPermMaxRevenue t v σ = vcgRevenue t (vcgPrefixMinBid v σ) σ := by
  rfl

/-- In any VCG Nash equilibrium $(b, \sigma)$ with $t_i > 0$, every positive slot $k$ satisfies
$b_{\sigma(k)} \le \mathrm{vcgPrefixMinBid}(v, \sigma)(\sigma(k))$. -/
theorem bid_le_vcgPrefixMinBid_of_isVCGNashEquilibrium {t v b : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (ht : ∀ i, 0 < t i) (hne : IsVCGNashEquilibrium t v b σ)
    {k : Fin N} (hk : 0 < k.1) :
    b (σ k) ≤ vcgPrefixMinBid v σ (σ k) := by
  obtain ⟨hanti, _, hhigh⟩ := (isVCGNashEquilibrium_iff_bid_bounds ht).mp hne
  rw [vcgPrefixMinBid_apply_pos v σ hk]
  refine Finset.le_inf' _ _ fun r hr ↦ ?_
  have hrk : r < k := (mem_filter.mp hr).2
  let rnext : Fin N := ⟨r.1 + 1, by have := hrk; have := k.2; omega⟩
  have hrnext_le : rnext ≤ k := Fin.le_def.mpr (by dsimp [rnext]; exact Nat.succ_le_of_lt hrk)
  exact (hanti hrnext_le).trans (hhigh r rnext rfl)

/-- **Sharp upper bound for any fixed queue order $\sigma$**: in every VCG Nash equilibrium
$(b, \sigma)$ with $t_i > 0$, the organizer's revenue is at most `vcgFixedPermMaxRevenue t v σ`,
with attainment by `vcgPrefixMinBid v σ`. -/
theorem vcgRevenue_le_vcgFixedPermMaxRevenue_of_isVCGNashEquilibrium {t v b : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (ht : ∀ i, 0 < t i) (hne : IsVCGNashEquilibrium t v b σ) :
    vcgRevenue t b σ ≤ vcgFixedPermMaxRevenue t v σ := by
  rw [vcgFixedPermMaxRevenue_def, vcgRevenue_eq_sum_sum, vcgRevenue_eq_sum_sum]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ ?_
  have hij : i < j := (mem_filter.mp hj).2
  have hjpos : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le i.1) hij
  have hprod : 0 ≤ t (σ i) * t (σ j) :=
    mul_nonneg (le_of_lt (ht (σ i))) (le_of_lt (ht (σ j)))
  exact mul_le_mul_of_nonneg_left
    (bid_le_vcgPrefixMinBid_of_isVCGNashEquilibrium ht hne hjpos) hprod

/-! ### Theorem 2: Extremal VCG Bids and Maximum Organizer Revenue for Sorted Queue Orders -/

/-- Extremal VCG bid profile $b_{\sigma(k)} = v_{\sigma(k-1)}$ (`main.tex:164`, with $b_{\sigma(0)}
= v_{\sigma(0)}$ at slot $0$) for a sorted queue permutation $\sigma$ with `Antitone (v ∘ σ)`. -/
def vcgMaxBid (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : Fin N → ℝ :=
  fun p ↦ v (σ (vcgPrevSlot (σ.symm p)))

/-- Definitional equality for `vcgMaxBid`. -/
theorem vcgMaxBid_def (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (p : Fin N) :
    vcgMaxBid v σ p = v (σ (vcgPrevSlot (σ.symm p))) := by
  rfl

/-- Evaluating `vcgMaxBid v σ` at slot $k$ yields $v_{\sigma(k-1)}$ (clamped to $v_{\sigma(0)}$ at
$k = 0$). -/
@[simp, grind =]
theorem vcgMaxBid_apply_slot (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    vcgMaxBid v σ (σ k) = v (σ (vcgPrevSlot k)) := by
  simp [vcgMaxBid_def]

/-- When `Antitone (v ∘ σ)`, `vcgPrefixMinBid v σ` coincides with `vcgMaxBid v σ` at every slot
$k \in \mathrm{Fin}\, N$. -/
theorem vcgPrefixMinBid_eq_vcgMaxBid_of_antitone {v : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (hσ : Antitone (v ∘ σ)) (k : Fin N) :
    vcgPrefixMinBid v σ (σ k) = vcgMaxBid v σ (σ k) := by
  rw [vcgMaxBid_apply_slot]
  by_cases hk : 0 < k.1
  · rw [vcgPrefixMinBid_apply_pos v σ hk]
    refine le_antisymm ?_ ?_
    · have hprev_lt : vcgPrevSlot k < k := Fin.lt_def.mpr (by simp only [val_vcgPrevSlot]; omega)
      exact Finset.inf'_le (fun r ↦ v (σ r)) (by simp [hprev_lt])
    · refine Finset.le_inf' _ _ fun r hr ↦ ?_
      have hrk : r < k := (mem_filter.mp hr).2
      have hr_le : r ≤ vcgPrevSlot k :=
        Fin.le_def.mpr (by simp only [val_vcgPrevSlot]; exact Nat.le_sub_one_of_lt hrk)
      exact hσ hr_le
  · have hk0 : k.1 = 0 := by omega
    rw [vcgPrefixMinBid_def]
    simp only [Equiv.symm_apply_apply, hk, ↓reduceDIte]
    split_ifs with h1
    · have hkeq : k = ⟨0, lt_trans Nat.zero_lt_one h1⟩ := Fin.ext hk0
      have hprev : vcgPrevSlot k = ⟨0, lt_trans Nat.zero_lt_one h1⟩ := Fin.ext (by simp [hk0])
      rw [hprev]
      have h01 : (⟨0, lt_trans Nat.zero_lt_one h1⟩ : Fin N) ≤ ⟨1, h1⟩ :=
        Fin.le_def.mpr (Nat.zero_le 1)
      exact max_eq_left (hσ h01)
    · have hkeq : k = vcgPrevSlot k := Fin.ext (by simp [hk0])
      rw [← hkeq]

/-- When $t_i > 0$ and $\sigma$ sorts $v_i$ in non-increasing order (`Antitone (v ∘ σ)`), the
extremal bid profile `vcgMaxBid v σ` forms a VCG Nash equilibrium (`main.tex:162-164`). -/
theorem isVCGNashEquilibrium_vcgMaxBid {t v : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) (hσ : Antitone (v ∘ σ)) :
    IsVCGNashEquilibrium t v (vcgMaxBid v σ) σ := by
  rw [isVCGNashEquilibrium_iff_bid_bounds ht]
  refine ⟨fun i j hij ↦ ?_, fun k k' hadj ↦ ?_, fun k k' hadj ↦ ?_⟩
  · simp only [Function.comp_apply, vcgMaxBid_apply_slot]
    exact hσ (Fin.le_def.mpr (Nat.sub_le_sub_right hij 1))
  · rw [vcgMaxBid_apply_slot]
    exact hσ ((vcgPrevSlot_le k).trans (Fin.le_def.mpr (by omega)))
  · rw [vcgMaxBid_apply_slot, vcgPrevSlot_of_adj hadj]

/-- Maximum VCG organizer revenue $\sum_i \sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j-1)}$
achievable for a sorted queue order $\sigma$ (`main.tex:156, 168`, repaired with shifted index
$v_{\sigma(j-1)}$ matching `b_{\sigma(k)} = v_{\sigma(k-1)}` in `main.tex:164`). -/
def vcgMaxRevenue (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N with i < j, t (σ i) * t (σ j) * v (σ (vcgPrevSlot j))

/-- Definitional equality for `vcgMaxRevenue`. -/
theorem vcgMaxRevenue_def (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    vcgMaxRevenue t v σ =
      ∑ i : Fin N, ∑ j : Fin N with i < j, t (σ i) * t (σ j) * v (σ (vcgPrevSlot j)) := by
  rfl

/-- Evaluating `vcgRevenue` at `vcgMaxBid v σ` yields `vcgMaxRevenue t v σ`. -/
@[simp]
theorem vcgRevenue_vcgMaxBid (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    vcgRevenue t (vcgMaxBid v σ) σ = vcgMaxRevenue t v σ := by
  rw [vcgRevenue_eq_sum_sum, vcgMaxRevenue_def]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [vcgMaxBid_apply_slot]

/-- When `Antitone (v ∘ σ)`, `vcgFixedPermMaxRevenue t v σ` equals `vcgMaxRevenue t v σ`. -/
theorem vcgFixedPermMaxRevenue_eq_vcgMaxRevenue_of_antitone {t v : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (hσ : Antitone (v ∘ σ)) :
    vcgFixedPermMaxRevenue t v σ = vcgMaxRevenue t v σ := by
  rw [vcgFixedPermMaxRevenue_def, ← vcgRevenue_vcgMaxBid, vcgRevenue_eq_sum_sum,
    vcgRevenue_eq_sum_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [vcgPrefixMinBid_eq_vcgMaxBid_of_antitone hσ j]

/-- **Theorem 2 upper bound (`main.tex:155-169`, repaired)**: for any VCG Nash equilibrium
$(b, \sigma)$ with $t_i > 0$, the organizer's revenue satisfies
`vcgRevenue t b σ ≤ vcgMaxRevenue t v σ`. -/
theorem vcgRevenue_le_vcgMaxRevenue_of_isVCGNashEquilibrium {t v b : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (ht : ∀ i, 0 < t i) (hne : IsVCGNashEquilibrium t v b σ) :
    vcgRevenue t b σ ≤ vcgMaxRevenue t v σ := by
  obtain ⟨_, _, hhigh⟩ := (isVCGNashEquilibrium_iff_bid_bounds ht).mp hne
  rw [vcgRevenue_eq_sum_sum, vcgMaxRevenue_def]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ ?_
  have hij : i < j := (mem_filter.mp hj).2
  have hadj : (vcgPrevSlot j).1 + 1 = j.1 := by
    rw [val_vcgPrevSlot]
    have : i.1 < j.1 := hij
    omega
  have hb : b (σ j) ≤ v (σ (vcgPrevSlot j)) := hhigh (vcgPrevSlot j) j hadj
  have hprod : 0 ≤ t (σ i) * t (σ j) :=
    mul_nonneg (le_of_lt (ht (σ i))) (le_of_lt (ht (σ j)))
  exact mul_le_mul_of_nonneg_left hb hprod

/-- **Theorem 2 (`main.tex:155-169`, repaired attainment and optimality for sorted $\sigma$)**: when
$t_i > 0$ and $\sigma$ sorts $v_i$ in non-increasing order (`Antitone (v ∘ σ)`), `vcgMaxBid v σ`
is a VCG Nash equilibrium achieving `vcgMaxRevenue t v σ`, which is the sharp upper bound on
organizer revenue across all VCG Nash equilibria with queue order $\sigma$. -/
theorem isVCGNashEquilibrium_vcgMaxBid_and_vcgRevenue_le {t v : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (ht : ∀ i, 0 < t i) (hσ : Antitone (v ∘ σ)) :
    IsVCGNashEquilibrium t v (vcgMaxBid v σ) σ ∧
      vcgRevenue t (vcgMaxBid v σ) σ = vcgMaxRevenue t v σ ∧
      ∀ b : Fin N → ℝ, IsVCGNashEquilibrium t v b σ →
        vcgRevenue t b σ ≤ vcgMaxRevenue t v σ :=
  ⟨isVCGNashEquilibrium_vcgMaxBid ht hσ, vcgRevenue_vcgMaxBid t v σ,
    fun _ hb ↦ vcgRevenue_le_vcgMaxRevenue_of_isVCGNashEquilibrium ht hb⟩

/-! ### Printed Formula Comparison and Compiling Counterexamples for Theorem 2 -/

/-- Display formula $\sum_i \sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j)}$ printed in
Theorem 2 (`main.tex:156, 168`) and the proof of Theorem 3 (`main.tex:237`), which equals the
truthful VCG revenue `vcgRevenue t v σ`. -/
def vcgPrintedRevenue (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N with i < j, t (σ i) * t (σ j) * v (σ j)

/-- Definitional equality for `vcgPrintedRevenue`. -/
theorem vcgPrintedRevenue_def (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    vcgPrintedRevenue t v σ =
      ∑ i : Fin N, ∑ j : Fin N with i < j, t (σ i) * t (σ j) * v (σ j) := by
  rfl

/-- Truthful bidding $b = v$ yields organizer revenue equal to `vcgPrintedRevenue t v σ`. -/
theorem vcgRevenue_truthful (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    vcgRevenue t v σ = vcgPrintedRevenue t v σ := by
  rw [vcgRevenue_eq_sum_sum, vcgPrintedRevenue_def]

/-- When $t_i > 0$ and `Antitone (v ∘ σ)`, the printed truthful-revenue formula
`vcgPrintedRevenue t v σ` is always at most `vcgMaxRevenue t v σ`. -/
theorem vcgPrintedRevenue_le_vcgMaxRevenue_of_antitone {t v : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (ht : ∀ i, 0 < t i) (hσ : Antitone (v ∘ σ)) :
    vcgPrintedRevenue t v σ ≤ vcgMaxRevenue t v σ := by
  rw [← vcgRevenue_truthful]
  exact vcgRevenue_le_vcgMaxRevenue_of_isVCGNashEquilibrium ht
    (isVCGNashEquilibrium_truthful_of_antitone ht hσ)

/-- **Counterexample 1 to Theorem 2 (`main.tex:156, 168`, `README.md#formalization-notes` Item
1a)**: for $N = 2$
participants with service times $t = (1, 1) > 0$, waiting-time values $w = (2, 1) > 0$, ratios
$v = w / t = (2, 1)$, and bid profile $b = (2, 2)$, we have $\sigma = \mathrm{Tuple.sortDesc}\, b
= 1$, `GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b`, and
`vcgRevenue t b 1 = 2 > 1 = vcgPrintedRevenue t v 1`. -/
theorem exists_vcgNashEquilibrium_vcgRevenue_gt_vcgPrintedRevenue :
    ∃ (t w b : Fin 2 → ℝ) (σ : Equiv.Perm (Fin 2)),
      (∀ i, 0 < t i) ∧ (∀ i, 0 < w i) ∧
        let v := timeValueRatio t w
        σ = Tuple.sortDesc b ∧
        Antitone (v ∘ σ) ∧
        GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b ∧
        IsVCGNashEquilibrium t v b σ ∧
        vcgPrintedRevenue t v σ < vcgRevenue t b σ := by
  let t : Fin 2 → ℝ := ![1, 1]
  let w : Fin 2 → ℝ := ![2, 1]
  let v : Fin 2 → ℝ := timeValueRatio t w
  let σ : Equiv.Perm (Fin 2) := 1
  let b : Fin 2 → ℝ := vcgMaxBid v σ
  have ht : ∀ i, 0 < t i := by intro i; fin_cases i <;> norm_num [t]
  have hw : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hσ : Antitone (v ∘ σ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [v, t, w, σ, timeValueRatio_apply]
  have hne : IsVCGNashEquilibrium t v b σ := isVCGNashEquilibrium_vcgMaxBid ht hσ
  have hsort : σ = Tuple.sortDesc b := by
    rw [Tuple.eq_sortDesc_iff]
    refine ⟨?_, ?_⟩
    · exact (isVCGNashEquilibrium_iff.mp hne).1
    · intro i j hij _
      simpa [σ] using hij
  have hgame : GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b :=
    (isNashEquilibrium_vcgMechanism_iff ht).mpr (hsort ▸ hne)
  have hfilter0 : ({j : Fin 2 | (0 : Fin 2) < j} : Finset (Fin 2)) = {1} := by decide
  have hfilter1 : ({j : Fin 2 | (1 : Fin 2) < j} : Finset (Fin 2)) = ∅ := by decide
  have hprev1 : vcgPrevSlot (1 : Fin 2) = 0 := by decide
  have hrev_max : vcgRevenue t b σ = 2 := by
    dsimp [b]
    rw [vcgRevenue_vcgMaxBid, vcgMaxRevenue_def, Fin.sum_univ_two,
      hfilter0, hfilter1, sum_singleton, sum_empty, hprev1]
    dsimp [σ, v, t, w]
    norm_num [timeValueRatio_apply]
  have hrev_print : vcgPrintedRevenue t v σ = 1 := by
    rw [vcgPrintedRevenue_def, Fin.sum_univ_two, hfilter0, hfilter1, sum_singleton, sum_empty]
    dsimp [v, t, w, σ]
    norm_num [timeValueRatio_apply]
  exact ⟨t, w, b, σ, ht, hw, hsort, hσ, hgame, hne, by linarith⟩

/-- **Counterexample 2 to Theorem 2 (`main.tex:162-164`, `README.md#formalization-notes` Item 1b)**:
for a non-antitone
queue permutation $\sigma$ satisfying Theorem 1's distance-2 monotonicity condition — specifically
$N = 3$, $t = (1, 1, 1)$, $w = (10, 2, 1)$, $v = (10, 2, 1)$, and $\sigma = \mathrm{swap}(0, 1)$
(so $v \circ \sigma = (2, 10, 1)$) — $\sigma$ admits VCG Nash equilibria (such as
`vcgPrefixMinBid v σ`), yet `vcgMaxBid v σ` fails `Antitone (vcgMaxBid v σ ∘ σ)` and is NOT a VCG
Nash equilibrium, and the maximum revenue for $\sigma$ is strictly less than `vcgMaxRevenue t v σ`
($6 < 22$). -/
theorem exists_nonAntitone_vcgEquilibrium_not_vcgMaxBid :
    ∃ (t w : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      (∀ i, 0 < t i) ∧ (∀ i, 0 < w i) ∧
        let v := timeValueRatio t w
        (∃ b, IsVCGNashEquilibrium t v b σ) ∧
        ¬IsVCGNashEquilibrium t v (vcgMaxBid v σ) σ ∧
        vcgFixedPermMaxRevenue t v σ < vcgMaxRevenue t v σ := by
  let t : Fin 3 → ℝ := ![1, 1, 1]
  let w : Fin 3 → ℝ := ![10, 2, 1]
  let v : Fin 3 → ℝ := timeValueRatio t w
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have ht : ∀ i, 0 < t i := by intro i; fin_cases i <;> norm_num [t]
  have hw : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 0 := by decide
  have hσ2 : σ 2 = 2 := by decide
  have hdist2 : ∀ i j : Fin 3, i.1 + 1 < j.1 → v (σ j) ≤ v (σ i) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    dsimp [v]
    rw [hσ0, hσ2]
    dsimp [t, w]
    norm_num [timeValueRatio_apply]
  have hex : ∃ b, IsVCGNashEquilibrium t v b σ :=
    (exists_isVCGNashEquilibrium_iff_dist2_antitone ht).mpr hdist2
  have hnot : ¬IsVCGNashEquilibrium t v (vcgMaxBid v σ) σ := by
    intro hne
    have hanti := (isVCGNashEquilibrium_iff.mp hne).1
    have h12 := hanti (show (1 : Fin 3) ≤ 2 by decide)
    simp only [Function.comp_apply, vcgMaxBid_apply_slot] at h12
    have hp1 : vcgPrevSlot (1 : Fin 3) = 0 := by decide
    have hp2 : vcgPrevSlot (2 : Fin 3) = 1 := by decide
    rw [hp1, hp2, hσ0, hσ1] at h12
    dsimp [v, t, w] at h12
    norm_num [timeValueRatio_apply] at h12
  have hlt : vcgFixedPermMaxRevenue t v σ < vcgMaxRevenue t v σ := by
    have h1 : vcgPrefixMinBid v σ (σ 1) = 2 := by
      rw [vcgPrefixMinBid_apply_pos v σ (by decide)]
      have hs : ({r : Fin 3 | r < (1 : Fin 3)} : Finset (Fin 3)) = {0} := by decide
      simp only [hs, Finset.inf'_singleton]
      dsimp [v]
      rw [hσ0]
      dsimp [t, w]
      norm_num [timeValueRatio_apply]
    have h2 : vcgPrefixMinBid v σ (σ 2) = 2 := by
      rw [vcgPrefixMinBid_apply_pos v σ (by decide)]
      have hs : ({r : Fin 3 | r < (2 : Fin 3)} : Finset (Fin 3)) = {0, 1} := by decide
      simp only [hs]
      rw [Finset.inf'_insert (H := Finset.singleton_nonempty _), Finset.inf'_singleton]
      dsimp [v]
      rw [hσ0, hσ1]
      dsimp [t, w]
      norm_num [timeValueRatio_apply]
    have hf0 : ({j : Fin 3 | (0 : Fin 3) < j} : Finset (Fin 3)) = {1, 2} := by decide
    have hf1 : ({j : Fin 3 | (1 : Fin 3) < j} : Finset (Fin 3)) = {2} := by decide
    have hf2 : ({j : Fin 3 | (2 : Fin 3) < j} : Finset (Fin 3)) = ∅ := by decide
    have hne12 : (1 : Fin 3) ≠ 2 := by decide
    have hfix : vcgFixedPermMaxRevenue t v σ = 6 := by
      rw [vcgFixedPermMaxRevenue_def, vcgRevenue_eq_sum_sum, Fin.sum_univ_three,
        hf0, hf1, hf2, sum_pair hne12, sum_singleton, sum_empty, h1, h2, hσ0, hσ1, hσ2]
      dsimp [t]
      norm_num
    have hmax : vcgMaxRevenue t v σ = 22 := by
      rw [vcgMaxRevenue_def, Fin.sum_univ_three, hf0, hf1, hf2, sum_pair hne12,
        sum_singleton, sum_empty]
      have hp1 : vcgPrevSlot (1 : Fin 3) = 0 := by decide
      have hp2 : vcgPrevSlot (2 : Fin 3) = 1 := by decide
      rw [hp1, hp2, hσ0, hσ1, hσ2]
      dsimp [v, t, w]
      norm_num [timeValueRatio_apply]
    linarith
  exact ⟨t, w, σ, ht, hw, hex, hnot, hlt⟩

/-- **Counterexample 3 to Theorem 2 (`main.tex:155-169`, `README.md#formalization-notes` Item 1c)**:
across ALL
permutations $\sigma'$ (not fixing a non-increasing $\sigma$), a non-sorted VCG Nash equilibrium
permitted by Theorem 1 can strictly exceed the maximum sorted-queue revenue `vcgMaxRevenue t v σ`!
Explicitly, for $N = 3$, $t = (1, 1, 100)$, $w = (10, 2, 100)$, $v = (10, 2, 1)$ (uniquely sorted
by $\sigma = 1$), the bid profile $b = (10, 1, 10)$ has $\sigma' = \mathrm{Tuple.sortDesc}\, b =
\mathrm{swap}(1, 2)$, forms a `GameTheory.IsNashEquilibrium` of `(vcgMechanism t).inducedGame v`,
and yields organizer revenue $1101 > 410 = \mathrm{vcgMaxRevenue}(t, v, 1) > 202 =
\mathrm{vcgPrintedRevenue}(t, v, 1)$. -/
theorem exists_vcgNashEquilibrium_nonSorted_revenue_gt_sortedMax :
    ∃ (t w b : Fin 3 → ℝ) (σ σ' : Equiv.Perm (Fin 3)),
      (∀ i, 0 < t i) ∧ (∀ i, 0 < w i) ∧
        let v := timeValueRatio t w
        Antitone (v ∘ σ) ∧
        σ' = Tuple.sortDesc b ∧
        GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b ∧
        IsVCGNashEquilibrium t v b σ' ∧
        vcgRevenue t b σ' = 1101 ∧
        vcgMaxRevenue t v σ = 410 ∧
        vcgMaxRevenue t v σ < vcgRevenue t b σ' := by
  let t : Fin 3 → ℝ := ![1, 1, 100]
  let w : Fin 3 → ℝ := ![10, 2, 100]
  let v : Fin 3 → ℝ := timeValueRatio t w
  let σ : Equiv.Perm (Fin 3) := 1
  let σ' : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let b : Fin 3 → ℝ := ![10, 1, 10]
  have ht : ∀ i, 0 < t i := by intro i; fin_cases i <;> norm_num [t]
  have hw : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hσ'0 : σ' 0 = 0 := by decide
  have hσ'1 : σ' 1 = 2 := by decide
  have hσ'2 : σ' 2 = 1 := by decide
  have hσ : Antitone (v ∘ σ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [v, t, w, σ, timeValueRatio_apply]; norm_num
  have hanti_b : Antitone (b ∘ σ') := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [b]
  have hsort : σ' = Tuple.sortDesc b := by
    rw [Tuple.eq_sortDesc_iff]
    refine ⟨hanti_b, fun i j hij heq ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [b]
  have hne : IsVCGNashEquilibrium t v b σ' := by
    rw [isVCGNashEquilibrium_iff_bid_bounds ht]
    refine ⟨hanti_b, fun k k' hadj ↦ ?_, fun k k' hadj ↦ ?_⟩
    · fin_cases k <;> fin_cases k' <;> simp at hadj <;>
        (dsimp [v]; simp only [hσ'0, hσ'1, hσ'2]; dsimp [t, w, b]; norm_num [timeValueRatio_apply])
    · fin_cases k <;> fin_cases k' <;> simp at hadj <;>
        (dsimp [v]; simp only [hσ'0, hσ'1, hσ'2]; dsimp [t, w, b]; norm_num [timeValueRatio_apply])
  have hgame : GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b :=
    (isNashEquilibrium_vcgMechanism_iff ht).mpr (hsort ▸ hne)
  have hf0 : ({j : Fin 3 | (0 : Fin 3) < j} : Finset (Fin 3)) = {1, 2} := by decide
  have hf1 : ({j : Fin 3 | (1 : Fin 3) < j} : Finset (Fin 3)) = {2} := by decide
  have hf2 : ({j : Fin 3 | (2 : Fin 3) < j} : Finset (Fin 3)) = ∅ := by decide
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have hrev_b : vcgRevenue t b σ' = 1101 := by
    rw [vcgRevenue_eq_sum_sum, Fin.sum_univ_three, hf0, hf1, hf2,
      sum_pair hne12, sum_singleton, sum_empty, hσ'0, hσ'1, hσ'2]
    dsimp [t, b]
    norm_num
  have hrev_max : vcgMaxRevenue t v σ = 410 := by
    rw [vcgMaxRevenue_def, Fin.sum_univ_three, hf0, hf1, hf2,
      sum_pair hne12, sum_singleton, sum_empty]
    have hp1 : vcgPrevSlot (1 : Fin 3) = 0 := by decide
    have hp2 : vcgPrevSlot (2 : Fin 3) = 1 := by decide
    rw [hp1, hp2]
    dsimp [v, t, w, σ]
    norm_num [timeValueRatio_apply]
  exact ⟨t, w, b, σ, σ', ht, hw, hσ, hsort, hgame, hne, hrev_b, hrev_max, by linarith⟩

end Papers.arxiv_2512_11185
