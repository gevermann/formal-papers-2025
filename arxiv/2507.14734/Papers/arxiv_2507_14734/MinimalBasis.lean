module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnaswami Alladi, "Basis partitions and
   their signature", arXiv:2507.14734, https://arxiv.org/abs/2507.14734. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14734.TwoModularCoords
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal Basis Partitions and Structural Characterization in $P_{o,d}$

Formalizes the backward construction of the minimal basis partition in $P_{o,d}$ for an arbitrary
integer rank vector, proves existence and uniqueness (`theorem_9`) and the length-and-corner
characterization (`theorem_10`), defines the minimal-basis counting functions directly in terms of
`TwoModGraph.IsMinBasis2Mod`, and proves that every minimal basis partition is a basis partition in
$P_{o,d}$ while refuting the converse.

## Main declarations

- `Papers.«arxiv-2507.14734».minBasisOfRankVector`: constructs the minimal basis 2-modular graph
  for any integer rank vector `r : Fin k → ℤ`.
- `Papers.«arxiv-2507.14734».theorem_9`: existence and uniqueness of a minimal basis partition in
  $P_{o,d}$ with prescribed successive rank vector.
- `Papers.«arxiv-2507.14734».theorem_10`: `g.IsMinBasis2Mod ↔ g.minBasis2ModChar`.
- `Papers.«arxiv-2507.14734».minBasis2ModCount`, `minBasis2ModLSigCount`, `minBasisEvenCount`,
  `minBasisOddCount`: counting functions defined directly via `TwoModGraph.IsMinBasis2Mod`.
- `Papers.«arxiv-2507.14734».TwoModGraph.IsMinBasis2Mod.isBasis2Mod`,
  `Papers.«arxiv-2507.14734».remark_1_not_converse`: inclusion of minimal basis partitions in
  basis partitions and counterexample to the converse.

## Source correspondence

Corresponds to Section 9 (`thm:9`, `thm:10`, Steps 1–5, Remark 1, `eq:9.9`, `eq:9.10`, `eq:9.15`,
`eq:9.16`) of K. Alladi, *Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

In the prose description of Step 3 of the minimal-basis construction (Section 9, Step 3), the
text writes $r_{k-1} > 0$ instead of $\delta_{k-1} = r_{k-1} - r^*_k > 0$, whereas the accompanying
Figure 4 (`newfig4.eps`) for ${\bf r} = (1, -4, 1, 2, -5)$ places $(2, 2, 1)$ below $D$ when
$r_3 = 1 > 0$ and $\delta_3 = 1 - 2 = -1 < 0$. Our backward recurrence `optOddSign` uses the exact
$\delta > 0$ criterion consistent with Figure 4 and `theorem_9`. See
`Papers/arxiv-2507.14734/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2507_14734

open Finset

/-! ### Backward Recurrence and Construction of `minBasisOfRankVector` -/

/-- Zero-padded extension of a rank vector `r : Fin k → ℤ` to `ℕ → ℤ`. -/
@[expose]
def rExtend {k : ℕ} (r : Fin k → ℤ) (i : ℕ) : ℤ :=
  if h : i < k then r ⟨i, h⟩ else 0

theorem rExtend_def {k : ℕ} (r : Fin k → ℤ) (i : ℕ) :
    rExtend r i = if h : i < k then r ⟨i, h⟩ else 0 := by rfl

/-- Backward recurrence helper for `optOddSign`. -/
@[expose]
def optOddRev (k : ℕ) (rExt : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | t + 1 =>
    let i := k - 1 - t
    let d := rExt i - rExt (i + 1) - optOddRev k rExt t
    if rExt i % 2 = 0 then 0 else if 0 < d then 1 else -1

/-- Optimal odd-corner sign $O^*_j \in \{-1, 0, 1\}$ at level $1 \le j \le k$ for rank vector
`r : Fin k → ℤ` (and $0$ outside $1 \dots k$). -/
@[expose]
def optOddSign (k : ℕ) (r : Fin k → ℤ) (j : ℕ) : ℤ :=
  if 1 ≤ j ∧ j ≤ k then optOddRev k (rExtend r) (k + 1 - j) else 0

theorem optOddSign_gt {k : ℕ} (r : Fin k → ℤ) {j : ℕ} (hj : k < j) :
    optOddSign k r j = 0 := by
  unfold optOddSign
  have hnot : ¬ (1 ≤ j ∧ j ≤ k) := by omega
  simp [hnot]

theorem optOddSign_step {k : ℕ} (r : Fin k → ℤ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    optOddSign k r j =
      let d := rExtend r (j - 1) - rExtend r j - optOddSign k r (j + 1)
      if rExtend r (j - 1) % 2 = 0 then 0 else if 0 < d then 1 else -1 := by
  have hrev : k + 1 - j = (k - j) + 1 := by omega
  have hi : k - 1 - (k - j) = j - 1 := by omega
  have hi1 : j - 1 + 1 = j := by omega
  have hnext : optOddSign k r (j + 1) = optOddRev k (rExtend r) (k - j) := by
    by_cases hjk : j = k
    · subst hjk
      simp [optOddSign, optOddRev]
    · have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ k := ⟨by omega, by omega⟩
      have hsub : k + 1 - (j + 1) = k - j := by omega
      unfold optOddSign
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte, hsub]
  conv_lhs => unfold optOddSign
  simp only [hj1, hj2, and_self, ↓reduceIte]
  rw [hrev, optOddRev, ← hnext]
  simp only [hi, hi1]

private theorem optOddSign_bounds (k : ℕ) (r : Fin k → ℤ) (j : ℕ) :
    optOddSign k r j = -1 ∨ optOddSign k r j = 0 ∨ optOddSign k r j = 1 := by
  by_cases hj : 1 ≤ j ∧ j ≤ k
  · rw [optOddSign_step r hj.1 hj.2]
    dsimp only
    split_ifs <;> simp
  · unfold optOddSign
    simp [hj]

private theorem optOddSign_mod_two {k : ℕ} (r : Fin k → ℤ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ k + 1) :
    (optOddSign k r j - rExtend r (j - 1)) % 2 = 0 := by
  by_cases hjk1 : j = k + 1
  · subst hjk1
    have hgt : k < k + 1 := by omega
    rw [optOddSign_gt r hgt]
    simp [rExtend]
  · have hj2' : j ≤ k := by omega
    rw [optOddSign_step r hj1 hj2']
    dsimp only
    split_ifs with heven _ <;> omega

/-- Optimal signed even-column difference $E^*_j$ at level $1 \le j \le k$ for rank vector `r`. -/
@[expose]
def optEvenDiff (k : ℕ) (r : Fin k → ℤ) (j : ℕ) : ℤ :=
  if 1 ≤ j ∧ j ≤ k then
    (rExtend r (j - 1) - rExtend r j - optOddSign k r j - optOddSign k r (j + 1)) / 2
  else 0

theorem two_mul_optEvenDiff {k : ℕ} (r : Fin k → ℤ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    2 * optEvenDiff k r j =
      rExtend r (j - 1) - rExtend r j - optOddSign k r j - optOddSign k r (j + 1) := by
  unfold optEvenDiff
  simp only [hj1, hj2, and_self, ↓reduceIte]
  have hm1 := optOddSign_mod_two r hj1 (by omega)
  have hm2 := optOddSign_mod_two r (j := j + 1) (by omega) (by omega)
  have hsub : j + 1 - 1 = j := by omega
  rw [hsub] at hm2
  omega

private theorem optEvenDiff_sign_compat {k : ℕ} (r : Fin k → ℤ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    (optOddSign k r j = 1 → 0 ≤ optEvenDiff k r j) ∧
      (optOddSign k r j = -1 → optEvenDiff k r j ≤ 0) := by
  have h2 := two_mul_optEvenDiff r hj1 hj2
  have hstep := optOddSign_step r hj1 hj2
  dsimp only at hstep
  constructor
  · intro ho1
    split_ifs at hstep with heven hpos
    · omega
    · omega
    · omega
  · intro hom1
    split_ifs at hstep with heven hpos
    · omega
    · omega
    · omega

/-- Construct the minimal basis 2-modular Ferrers graph associated with the integer rank vector
`r : Fin k → ℤ`. -/
@[expose]
def minBasisOfRankVector (k : ℕ) (r : Fin k → ℤ) : TwoModGraph :=
  TwoModGraph.ofCoords k
    (decide (∃ hk : 0 < k, r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0))
    (fun j ↦ if 1 ≤ j ∧ j ≤ k then Int.toNat (optEvenDiff k r j) else 0)
    (fun j ↦ if 1 ≤ j ∧ j ≤ k then Int.toNat (-optEvenDiff k r j) else 0)
    (fun j ↦ decide (1 ≤ j ∧ j ≤ k ∧ optOddSign k r j = 1))
    (fun j ↦ decide (1 ≤ j ∧ j ≤ k ∧ optOddSign k r j = -1))
    (by
      intro hd1
      simp only [decide_eq_true_eq] at hd1
      obtain ⟨hk, hr0⟩ := hd1
      have h1k : 1 ≤ k := by omega
      have hstep := optOddSign_step r h1k (le_refl k)
      have hrExt_km1 : rExtend r (k - 1) = 0 := by simp [rExtend, hk, hr0]
      have hrExt_k : rExtend r k = 0 := by simp [rExtend]
      have ho_kp1 : optOddSign k r (k + 1) = 0 := optOddSign_gt r (by omega)
      have ho_k : optOddSign k r k = 0 := by
        rw [hstep]
        simp [hrExt_km1]
      have he_k : optEvenDiff k r k = 0 := by
        have h2 := two_mul_optEvenDiff r h1k (le_refl k)
        omega
      refine ⟨hk, ?_, ?_, ?_, ?_⟩ <;> simp [h1k, he_k, ho_k])

@[simp]
theorem durfee_minBasisOfRankVector (k : ℕ) (r : Fin k → ℤ) :
    (minBasisOfRankVector k r).durfee = k :=
  TwoModGraph.durfee_ofCoords _ _ _ _ _ _ _

theorem durfeeOne_minBasisOfRankVector (k : ℕ) (r : Fin k → ℤ) :
    (minBasisOfRankVector k r).durfeeOne =
      decide (∃ hk : 0 < k, r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0) :=
  TwoModGraph.durfeeOne_ofCoords _ _ _ _ _ _ _

theorem rightEvenMult_minBasisOfRankVector {k : ℕ} (r : Fin k → ℤ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    (minBasisOfRankVector k r).rightEvenMult j =
      if 1 ≤ j ∧ j ≤ k then Int.toNat (optEvenDiff k r j) else 0 :=
  TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hj1 hj2

theorem bottomEvenMult_minBasisOfRankVector {k : ℕ} (r : Fin k → ℤ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    (minBasisOfRankVector k r).bottomEvenMult j =
      if 1 ≤ j ∧ j ≤ k then Int.toNat (-optEvenDiff k r j) else 0 :=
  TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj1 hj2

theorem rightOdd_minBasisOfRankVector {k : ℕ} (r : Fin k → ℤ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    (minBasisOfRankVector k r).rightOdd j = decide (1 ≤ j ∧ j ≤ k ∧ optOddSign k r j = 1) :=
  TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hj1 hj2

theorem bottomOdd_minBasisOfRankVector {k : ℕ} (r : Fin k → ℤ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    (minBasisOfRankVector k r).bottomOdd j = decide (1 ≤ j ∧ j ≤ k ∧ optOddSign k r j = -1) :=
  TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj1 hj2

/-- The successive rank vector of `minBasisOfRankVector k r` equals `r`. -/
theorem succRank2Mod_minBasisOfRankVector (k : ℕ) (r : Fin k → ℤ) (i : Fin k) :
    (minBasisOfRankVector k r).succRank2Mod
      (i.cast (durfee_minBasisOfRankVector k r).symm) = r i := by
  let μ := minBasisOfRankVector k r
  rw [TwoModGraph.succRank2Mod_eq_coords]
  simp only [Fin.val_cast, durfee_minBasisOfRankVector]
  have ho_diff : ∀ j ∈ Finset.Icc 1 k,
      ((if μ.rightOdd j then (1 : ℤ) else 0) - (if μ.bottomOdd j then (1 : ℤ) else 0)) =
        optOddSign k r j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    change ((if (minBasisOfRankVector k r).rightOdd j then (1 : ℤ) else 0) -
      (if (minBasisOfRankVector k r).bottomOdd j then (1 : ℤ) else 0)) = optOddSign k r j
    rw [rightOdd_minBasisOfRankVector r hj.1 hj.2, bottomOdd_minBasisOfRankVector r hj.1 hj.2]
    rcases optOddSign_bounds k r j with h | h | h <;> simp [hj.1, hj.2, h]
  have he_diff : ∀ j ∈ Finset.Icc 1 k,
      ((μ.rightEvenMult j : ℤ) - μ.bottomEvenMult j) = optEvenDiff k r j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    change (((minBasisOfRankVector k r).rightEvenMult j : ℤ) -
      (minBasisOfRankVector k r).bottomEvenMult j) = optEvenDiff k r j
    rw [rightEvenMult_minBasisOfRankVector r hj.1 hj.2,
      bottomEvenMult_minBasisOfRankVector r hj.1 hj.2]
    simp only [hj.1, hj.2, and_self, ↓reduceIte]
    omega
  have hterm : ∀ j ∈ Finset.Icc (i.1 + 1) k,
      (2 * ((μ.rightEvenMult j : ℤ) - μ.bottomEvenMult j) +
        2 * ((if μ.rightOdd j then (1 : ℤ) else 0) -
          (if μ.bottomOdd j then (1 : ℤ) else 0))) =
      (rExtend r (j - 1) + optOddSign k r j) -
        (rExtend r j + optOddSign k r (j + 1)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_all : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, hj.2⟩
    rw [he_diff j hj_all, ho_diff j hj_all, two_mul_optEvenDiff r (by omega) hj.2]
    ring
  rw [Finset.sum_congr rfl hterm]
  have htel : ∀ m : ℕ, i.1 ≤ m → m ≤ k →
      (∑ j ∈ Finset.Icc (i.1 + 1) m,
        ((rExtend r (j - 1) + optOddSign k r j) -
          (rExtend r j + optOddSign k r (j + 1)))) =
      (rExtend r i.1 + optOddSign k r (i.1 + 1)) -
        (rExtend r m + optOddSign k r (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro him _
      have hi0 : i.1 = 0 := by omega
      simp [hi0]
    | succ m ih =>
      intro him hmk
      by_cases heq : i.1 = m + 1
      · rw [heq]
        simp
      · have him' : i.1 ≤ m := by omega
        have hIcc : Finset.Icc (i.1 + 1) (m + 1) =
            insert (m + 1) (Finset.Icc (i.1 + 1) m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih him' (by omega)]
        simp only [Nat.add_sub_cancel]
        ring
  rw [htel k (le_of_lt i.2) (le_refl k)]
  have hi_mem : i.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [ho_diff (i.1 + 1) hi_mem]
  have hrk : rExtend r k = 0 := by simp [rExtend]
  have hok : optOddSign k r (k + 1) = 0 := optOddSign_gt r (by omega)
  have hri : rExtend r i.1 = r i := by simp [rExtend, i.2]
  rw [hrk, hok, hri]
  ring

/-- `minBasisOfRankVector k r` satisfies the structural characterization `minBasis2ModChar`. -/
theorem minBasis2ModChar_minBasisOfRankVector (k : ℕ) (r : Fin k → ℤ) :
    (minBasisOfRankVector k r).minBasis2ModChar := by
  let μ := minBasisOfRankVector k r
  rw [TwoModGraph.minBasis2ModChar_iff]
  refine ⟨?_, ?_⟩
  · rw [basisChar_iff]
    intro j hjR hjB
    have hbd := rowLens_mem_bounds μ.diagram.durfeeRightArm_rowLen_zero_le hjR
    rw [← TwoModGraph.durfee_def, durfee_minBasisOfRankVector] at hbd
    have hRpos : 0 < rightColMult μ.diagram j := by
      rw [rightColMult_def]; exact List.count_pos_iff.mpr hjR
    have hBpos : 0 < bottomRowMult μ.diagram j := by
      rw [bottomRowMult_def]; exact List.count_pos_iff.mpr hjB
    rw [(minBasisOfRankVector k r).rightColMult_eq_even_add_odd j,
      rightEvenMult_minBasisOfRankVector r hbd.1 hbd.2,
      rightOdd_minBasisOfRankVector r hbd.1 hbd.2] at hRpos
    rw [(minBasisOfRankVector k r).bottomRowMult_eq_even_add_odd j,
      bottomEvenMult_minBasisOfRankVector r hbd.1 hbd.2,
      bottomOdd_minBasisOfRankVector r hbd.1 hbd.2] at hBpos
    simp only [hbd.1, hbd.2, and_self, ↓reduceIte, true_and] at hRpos hBpos
    have hcompat := optEvenDiff_sign_compat r hbd.1 hbd.2
    rcases optOddSign_bounds k r j with ho | ho | ho
    · have hle := hcompat.2 ho
      simp [ho] at hRpos; omega
    · simp [ho] at hRpos hBpos; omega
    · have hge := hcompat.1 ho
      simp [ho] at hBpos; omega
  · intro hk hr0
    have hd : (minBasisOfRankVector k r).durfee = k := durfee_minBasisOfRankVector k r
    have hk' : 0 < k := hd ▸ hk
    have hr_eq := succRank2Mod_minBasisOfRankVector k r ⟨k - 1, Nat.sub_lt hk' Nat.one_pos⟩
    have hidx : (⟨k - 1, Nat.sub_lt hk' Nat.one_pos⟩ : Fin k).cast hd.symm =
        ⟨(minBasisOfRankVector k r).durfee - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
      apply Fin.ext; simp only [Fin.val_cast]; omega
    rw [hidx, hr0] at hr_eq
    have hd1 : (minBasisOfRankVector k r).durfeeOne = true := by
      rw [durfeeOne_minBasisOfRankVector, decide_eq_true_eq]
      exact ⟨hk', hr_eq.symm⟩
    exact (((minBasisOfRankVector k r).durfeeOne_eq_true).mp hd1).2

/-! ### Dynamic-Programming Lipschitz Lower Bound and Proofs of Theorems 9 and 10 -/

private def minCostDP (rExt : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | j + 1, s =>
    let d := rExt j - rExt (j + 1) - s
    if rExt j % 2 = 0 then
      ((j + 1 : ℕ) : ℤ) * |d| + minCostDP rExt j 0
    else
      min (((j + 1 : ℕ) : ℤ) * |d - 1| + minCostDP rExt j 1)
        (((j + 1 : ℕ) : ℤ) * |d + 1| + minCostDP rExt j (-1))

private theorem abs_abs_sub_abs_le (a b : ℤ) : |(|a| - |b|)| ≤ |a - b| := by
  have h1 := abs_choice a
  have h2 := abs_choice b
  have h3 := abs_choice (|a| - |b|)
  have h4 := abs_choice (a - b)
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hab := abs_nonneg (a - b)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> omega

private theorem abs_minCostDP_sub_le (rExt : ℕ → ℤ) (j : ℕ) (s₁ s₂ : ℤ) :
    |minCostDP rExt j s₁ - minCostDP rExt j s₂| ≤ (j : ℤ) * |s₁ - s₂| := by
  induction j generalizing s₁ s₂ with
  | zero => simp [minCostDP]
  | succ j ih =>
    simp only [minCostDP]
    let d₁ := rExt j - rExt (j + 1) - s₁
    let d₂ := rExt j - rExt (j + 1) - s₂
    have htri1 : |(|d₁| - |d₂|)| ≤ |s₁ - s₂| := by
      have hd : d₁ - d₂ = -(s₁ - s₂) := by dsimp only [d₁, d₂]; ring
      exact (abs_abs_sub_abs_le d₁ d₂).trans_eq (by rw [hd, abs_neg])
    split_ifs with heven
    · have hdiff : (((j + 1 : ℕ) : ℤ) * |d₁| + minCostDP rExt j 0) -
          (((j + 1 : ℕ) : ℤ) * |d₂| + minCostDP rExt j 0) =
          ((j + 1 : ℕ) : ℤ) * (|d₁| - |d₂|) := by ring
      rw [hdiff, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left htri1 (by positivity)
    · have htriA : |(|d₁ - 1| - |d₂ - 1|)| ≤ |s₁ - s₂| := by
        have hd : (d₁ - 1) - (d₂ - 1) = -(s₁ - s₂) := by dsimp only [d₁, d₂]; ring
        exact (abs_abs_sub_abs_le (d₁ - 1) (d₂ - 1)).trans_eq (by rw [hd, abs_neg])
      have htriB : |(|d₁ + 1| - |d₂ + 1|)| ≤ |s₁ - s₂| := by
        have hd : (d₁ + 1) - (d₂ + 1) = -(s₁ - s₂) := by dsimp only [d₁, d₂]; ring
        exact (abs_abs_sub_abs_le (d₁ + 1) (d₂ + 1)).trans_eq (by rw [hd, abs_neg])
      have hA : |(((j + 1 : ℕ) : ℤ) * |d₁ - 1|) - (((j + 1 : ℕ) : ℤ) * |d₂ - 1|)| ≤
          ((j + 1 : ℕ) : ℤ) * |s₁ - s₂| := by
        rw [← mul_sub, abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left htriA (by positivity)
      have hB : |(((j + 1 : ℕ) : ℤ) * |d₁ + 1|) - (((j + 1 : ℕ) : ℤ) * |d₂ + 1|)| ≤
          ((j + 1 : ℕ) : ℤ) * |s₁ - s₂| := by
        rw [← mul_sub, abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left htriB (by positivity)
      have hih1 := abs_le.mp (ih 1 1)
      have hih2 := abs_le.mp (ih (-1) (-1))
      rw [sub_self, abs_zero, mul_zero] at hih1 hih2
      rw [abs_le] at hA hB ⊢
      rcases le_total (((j + 1 : ℕ) : ℤ) * |d₁ - 1| + minCostDP rExt j 1)
          (((j + 1 : ℕ) : ℤ) * |d₁ + 1| + minCostDP rExt j (-1)) with hm1 | hm1 <;>
        rcases le_total (((j + 1 : ℕ) : ℤ) * |d₂ - 1| + minCostDP rExt j 1)
          (((j + 1 : ℕ) : ℤ) * |d₂ + 1| + minCostDP rExt j (-1)) with hm2 | hm2
      · rw [min_eq_left hm1, min_eq_left hm2]; constructor <;> linarith
      · rw [min_eq_left hm1, min_eq_right hm2]; constructor <;> linarith
      · rw [min_eq_right hm1, min_eq_left hm2]; constructor <;> linarith
      · rw [min_eq_right hm1, min_eq_right hm2]; constructor <;> linarith

private theorem minCostDP_branch_gap {rExt : ℕ → ℤ} {j : ℕ} {s : ℤ}
    (hodd : rExt j % 2 ≠ 0) (hs : (s - rExt (j + 1)) % 2 = 0) :
    let d := rExt j - rExt (j + 1) - s
    (0 < d →
      minCostDP rExt (j + 1) s = ((j + 1 : ℕ) : ℤ) * |d - 1| + minCostDP rExt j 1 ∧
        ((j + 1 : ℕ) : ℤ) * |d - 1| + minCostDP rExt j 1 + 2 ≤
          ((j + 1 : ℕ) : ℤ) * |d + 1| + minCostDP rExt j (-1)) ∧
    (¬ 0 < d →
      minCostDP rExt (j + 1) s = ((j + 1 : ℕ) : ℤ) * |d + 1| + minCostDP rExt j (-1) ∧
        ((j + 1 : ℕ) : ℤ) * |d + 1| + minCostDP rExt j (-1) + 2 ≤
          ((j + 1 : ℕ) : ℤ) * |d - 1| + minCostDP rExt j 1) := by
  dsimp only
  set d := rExt j - rExt (j + 1) - s
  have hd_odd : d % 2 ≠ 0 := by omega
  have hlip := abs_minCostDP_sub_le rExt j 1 (-1)
  have h1m1 : |(1 : ℤ) - (-1)| = 2 := by decide
  rw [h1m1, abs_le] at hlip
  constructor
  · intro hpos
    have hd1 : |d - 1| = d - 1 := abs_of_nonneg (by omega)
    have hd2 : |d + 1| = d + 1 := abs_of_nonneg (by omega)
    have hgap : ((j + 1 : ℕ) : ℤ) * |d - 1| + minCostDP rExt j 1 + 2 ≤
        ((j + 1 : ℕ) : ℤ) * |d + 1| + minCostDP rExt j (-1) := by
      rw [hd1, hd2]
      have : ((j + 1 : ℕ) : ℤ) * (d + 1) - ((j + 1 : ℕ) : ℤ) * (d - 1) =
          2 * (j : ℤ) + 2 := by push_cast; ring
      linarith
    refine ⟨?_, hgap⟩
    simp only [minCostDP, hodd, ↓reduceIte]
    change min (((j + 1 : ℕ) : ℤ) * |d - 1| + minCostDP rExt j 1)
      (((j + 1 : ℕ) : ℤ) * |d + 1| + minCostDP rExt j (-1)) = _
    exact min_eq_left (by omega)
  · intro hle
    have hd_neg : d ≤ -1 := by omega
    have hd1 : |d - 1| = 1 - d := by
      have : d - 1 ≤ 0 := by omega
      rw [abs_of_nonpos this]; ring
    have hd2 : |d + 1| = -1 - d := by
      have : d + 1 ≤ 0 := by omega
      rw [abs_of_nonpos this]; ring
    have hgap : ((j + 1 : ℕ) : ℤ) * |d + 1| + minCostDP rExt j (-1) + 2 ≤
        ((j + 1 : ℕ) : ℤ) * |d - 1| + minCostDP rExt j 1 := by
      rw [hd1, hd2]
      have : ((j + 1 : ℕ) : ℤ) * (1 - d) - ((j + 1 : ℕ) : ℤ) * (-1 - d) =
          2 * (j : ℤ) + 2 := by push_cast; ring
      linarith
    refine ⟨?_, hgap⟩
    simp only [minCostDP, hodd, ↓reduceIte]
    change min (((j + 1 : ℕ) : ℤ) * |d - 1| + minCostDP rExt j 1)
      (((j + 1 : ℕ) : ℤ) * |d + 1| + minCostDP rExt j (-1)) = _
    exact min_eq_right (by omega)

/-- Signed odd-corner indicator $O_j(h) \in \{-1, 0, 1\}$ of a 2-modular graph `h` at level `j`. -/
@[expose]
def graphOddSign (h : TwoModGraph) (j : ℕ) : ℤ :=
  if 1 ≤ j ∧ j ≤ h.durfee then
    (if h.rightOdd j then (1 : ℤ) else 0) - (if h.bottomOdd j then (1 : ℤ) else 0)
  else 0

theorem graphOddSign_def (h : TwoModGraph) (j : ℕ) :
    graphOddSign h j =
      if 1 ≤ j ∧ j ≤ h.durfee then
        (if h.rightOdd j then (1 : ℤ) else 0) - (if h.bottomOdd j then (1 : ℤ) else 0)
      else 0 := by rfl

theorem graphOddSign_mod_two {k : ℕ} {r : Fin k → ℤ} {h : TwoModGraph}
    (hd : h.durfee = k)
    (hr : ∀ i : Fin k, h.succRank2Mod (i.cast hd.symm) = r i) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 →
      (graphOddSign h j - rExtend r (j - 1)) % 2 = 0 := by
  intro j hj1 hj2
  by_cases hjk1 : j = k + 1
  · subst hjk1
    simp [graphOddSign, hd, rExtend]
  · have hjk : j ≤ k := by omega
    have hi : j - 1 < k := by omega
    have hrank := hr ⟨j - 1, hi⟩
    rw [TwoModGraph.succRank2Mod_eq_coords] at hrank
    have hsub : j - 1 + 1 = j := by omega
    simp only [Fin.val_cast, hsub] at hrank
    have hsum_even : (∑ l ∈ Finset.Icc j h.durfee,
        (2 * ((h.rightEvenMult l : ℤ) - h.bottomEvenMult l) +
          2 * ((if h.rightOdd l then (1 : ℤ) else 0) -
            (if h.bottomOdd l then (1 : ℤ) else 0)))) % 2 = 0 := by
      have : ∀ x ∈ Finset.Icc j h.durfee,
          (2 * ((h.rightEvenMult x : ℤ) - h.bottomEvenMult x) +
            2 * ((if h.rightOdd x then (1 : ℤ) else 0) -
              (if h.bottomOdd x then (1 : ℤ) else 0))) =
          2 * (((h.rightEvenMult x : ℤ) - h.bottomEvenMult x) +
            ((if h.rightOdd x then (1 : ℤ) else 0) -
              (if h.bottomOdd x then (1 : ℤ) else 0))) := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
      omega
    have hgo : graphOddSign h j =
        (if h.rightOdd j then (1 : ℤ) else 0) - (if h.bottomOdd j then (1 : ℤ) else 0) := by
      simp [graphOddSign, hd, hj1, hjk]
    have hre : rExtend r (j - 1) = r ⟨j - 1, hi⟩ := by simp [rExtend, hi]
    omega

theorem graph_evenDiff_eq {k : ℕ} {r : Fin k → ℤ} {h : TwoModGraph}
    (hd : h.durfee = k)
    (hr : ∀ i : Fin k, h.succRank2Mod (i.cast hd.symm) = r i)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    2 * ((h.rightEvenMult j : ℤ) - h.bottomEvenMult j) =
      rExtend r (j - 1) - rExtend r j - graphOddSign h j - graphOddSign h (j + 1) := by
  have hi : j - 1 < k := by omega
  have hdiff := h.rankDiff2Mod_eq ((⟨j - 1, hi⟩ : Fin k).cast hd.symm)
  have hsub1 : j - 1 + 1 = j := by omega
  have hsub2 : j - 1 + 2 = j + 1 := by omega
  simp only [Fin.val_cast, hsub1, hsub2] at hdiff
  have hr1 : h.succRank2Mod ((⟨j - 1, hi⟩ : Fin k).cast hd.symm) = rExtend r (j - 1) := by
    rw [hr ⟨j - 1, hi⟩]; simp [rExtend, hi]
  have hr2 : (if hlt : j < h.durfee then h.succRank2Mod ⟨j, hlt⟩ else 0) = rExtend r j := by
    by_cases hlt : j < k
    · have hlt' : j < h.durfee := by omega
      have hcast : (⟨j, hlt'⟩ : Fin h.durfee) = (⟨j, hlt⟩ : Fin k).cast hd.symm := rfl
      simp only [hlt', ↓reduceDIte, hcast, hr ⟨j, hlt⟩, rExtend, hlt]
    · have hlt' : ¬ j < h.durfee := by omega
      simp [hlt', hlt, rExtend]
  have ho1 : ((if h.rightOdd j then (1 : ℤ) else 0) -
      (if h.bottomOdd j then (1 : ℤ) else 0)) = graphOddSign h j := by
    simp [graphOddSign, hd, hj1, hj2]
  have ho2 : (if j < h.durfee then
      ((if h.rightOdd (j + 1) then (1 : ℤ) else 0) -
        (if h.bottomOdd (j + 1) then (1 : ℤ) else 0)) else 0) = graphOddSign h (j + 1) := by
    by_cases hlt : j < k
    · have hlt' : j < h.durfee := by omega
      have hc : 1 ≤ j + 1 ∧ j + 1 ≤ h.durfee := ⟨by omega, by omega⟩
      simp [hlt', graphOddSign, hc]
    · have hlt' : ¬ j < h.durfee := by omega
      simp [hlt', graphOddSign]
  rw [hr1, hr2, ho1, ho2] at hdiff
  linarith

private theorem dp_le_graph_evenSum {k : ℕ} {r : Fin k → ℤ} {h : TwoModGraph}
    (hd : h.durfee = k)
    (hr : ∀ i : Fin k, h.succRank2Mod (i.cast hd.symm) = r i) :
    ∀ m ≤ k,
      minCostDP (rExtend r) m (graphOddSign h (m + 1)) ≤
        ∑ j ∈ Finset.Icc 1 m, 2 * (j : ℤ) * ((h.rightEvenMult j : ℤ) + h.bottomEvenMult j) := by
  intro m
  induction m with
  | zero => intro _; simp [minCostDP]
  | succ m ih =>
    intro hmk
    have hprev := ih (by omega)
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hev := graph_evenDiff_eq hd hr (j := m + 1) (by omega) hmk
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub] at hev
    have habs : |2 * ((h.rightEvenMult (m + 1) : ℤ) - h.bottomEvenMult (m + 1))| ≤
        2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
      rw [abs_le]; omega
    have hmod := graphOddSign_mod_two hd hr (m + 1) (by omega) (by omega)
    rw [hsub] at hmod
    have hgo_bd : graphOddSign h (m + 1) = -1 ∨ graphOddSign h (m + 1) = 0 ∨
        graphOddSign h (m + 1) = 1 := by
      have hc : 1 ≤ m + 1 ∧ m + 1 ≤ h.durfee := ⟨by omega, by omega⟩
      simp only [graphOddSign, hc, and_self, ↓reduceIte]
      cases h.rightOdd (m + 1) <;> cases h.bottomOdd (m + 1) <;> simp
    simp only [minCostDP]
    split_ifs with heven
    · have hgo0 : graphOddSign h (m + 1) = 0 := by
        rcases hgo_bd with h0 | h0 | h0 <;> omega
      rw [hgo0] at hprev hev
      have hterm : ((m + 1 : ℕ) : ℤ) *
          |rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1)| ≤
          2 * ((m + 1 : ℕ) : ℤ) *
            ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
        have h1 : |rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1)| ≤
            2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
          have heq : rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1) =
              2 * ((h.rightEvenMult (m + 1) : ℤ) - h.bottomEvenMult (m + 1)) := by linarith
          rwa [heq]
        calc ((m + 1 : ℕ) : ℤ) *
              |rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1)|
            ≤ ((m + 1 : ℕ) : ℤ) *
                (2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * ((m + 1 : ℕ) : ℤ) *
                ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by ring
      linarith
    · rcases hgo_bd with hgo | hgo | hgo
      · rw [hgo] at hprev hev
        have h1 : |rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1) + 1| ≤
            2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
          have heq : rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1) + 1 =
              2 * ((h.rightEvenMult (m + 1) : ℤ) - h.bottomEvenMult (m + 1)) := by linarith
          rwa [heq]
        have hterm : ((m + 1 : ℕ) : ℤ) *
            |rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1) + 1| ≤
            2 * ((m + 1 : ℕ) : ℤ) *
              ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
          calc _ ≤ ((m + 1 : ℕ) : ℤ) *
              (2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring
        have hm := min_le_right
          (((m + 1 : ℕ) : ℤ) *
            |rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1) - 1| +
            minCostDP (rExtend r) m 1)
          (((m + 1 : ℕ) : ℤ) *
            |rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1) + 1| +
            minCostDP (rExtend r) m (-1))
        linarith
      · omega
      · rw [hgo] at hprev hev
        have h1 : |rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1) - 1| ≤
            2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
          have heq : rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1) - 1 =
              2 * ((h.rightEvenMult (m + 1) : ℤ) - h.bottomEvenMult (m + 1)) := by linarith
          rwa [heq]
        have hterm : ((m + 1 : ℕ) : ℤ) *
            |rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1) - 1| ≤
            2 * ((m + 1 : ℕ) : ℤ) *
              ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
          calc _ ≤ ((m + 1 : ℕ) : ℤ) *
              (2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring
        have hm := min_le_left
          (((m + 1 : ℕ) : ℤ) *
            |rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1) - 1| +
            minCostDP (rExtend r) m 1)
          (((m + 1 : ℕ) : ℤ) *
            |rExtend r m - rExtend r (m + 1) - graphOddSign h (m + 1 + 1) + 1| +
            minCostDP (rExtend r) m (-1))
        linarith

private theorem minBasis_evenSum_eq_dp (k : ℕ) (r : Fin k → ℤ) :
    ∀ m ≤ k,
      ∑ j ∈ Finset.Icc 1 m,
          2 * (j : ℤ) *
            (((minBasisOfRankVector k r).rightEvenMult j : ℤ) +
              (minBasisOfRankVector k r).bottomEvenMult j) =
        minCostDP (rExtend r) m (optOddSign k r (m + 1)) := by
  let μ := minBasisOfRankVector k r
  intro m
  induction m with
  | zero => intro _; simp [minCostDP]
  | succ m ih =>
    intro hmk
    have hprev := ih (by omega)
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hprev]
    have h1m : 1 ≤ m + 1 := by omega
    have hev : 2 * (((μ.rightEvenMult (m + 1) : ℤ) + μ.bottomEvenMult (m + 1))) =
        |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 1) -
          optOddSign k r (m + 2)| := by
      dsimp only [μ, minBasisOfRankVector]
      rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ h1m hmk,
        TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ h1m hmk]
      simp only [h1m, hmk, and_self, ↓reduceIte]
      have h2 := two_mul_optEvenDiff r h1m hmk
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at h2
      rw [← h2]
      rcases le_total 0 (optEvenDiff k r (m + 1)) with hge | hle
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonpos (by omega)]; omega
    have hmul : 2 * ((m + 1 : ℕ) : ℤ) *
        (((μ.rightEvenMult (m + 1) : ℤ) + μ.bottomEvenMult (m + 1))) =
        ((m + 1 : ℕ) : ℤ) *
          |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 1) -
            optOddSign k r (m + 2)| := by
      calc 2 * ((m + 1 : ℕ) : ℤ) * (((μ.rightEvenMult (m + 1) : ℤ) + μ.bottomEvenMult (m + 1)))
          = ((m + 1 : ℕ) : ℤ) *
              (2 * (((μ.rightEvenMult (m + 1) : ℤ) + μ.bottomEvenMult (m + 1)))) := by ring
        _ = _ := by rw [hev]
    rw [hmul]
    have hstep := optOddSign_step r h1m hmk
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub] at hstep
    dsimp only at hstep
    have hs_mod := optOddSign_mod_two r (j := m + 2) (by omega) (by omega)
    have hsub2 : m + 2 - 1 = m + 1 := by omega
    rw [hsub2] at hs_mod
    by_cases heven : rExtend r m % 2 = 0
    · simp only [heven, ↓reduceIte] at hstep
      simp only [minCostDP, heven, ↓reduceIte, hstep, sub_zero]
    · simp only [heven, ↓reduceIte] at hstep
      have hgap := minCostDP_branch_gap (j := m) (s := optOddSign k r (m + 2)) heven hs_mod
      dsimp only at hgap
      by_cases hpos : 0 < rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 2)
      · simp only [hpos, ↓reduceIte] at hstep
        rw [(hgap.1 hpos).1, hstep]
        have heq1 : rExtend r m - rExtend r (m + 1) - 1 - optOddSign k r (m + 2) =
            rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 2) - 1 := by ring
        rw [heq1]
      · simp only [hpos, ↓reduceIte] at hstep
        rw [(hgap.2 hpos).1, hstep]
        have heq : rExtend r m - rExtend r (m + 1) - -1 - optOddSign k r (m + 2) =
            rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 2) + 1 := by ring
        rw [heq]

private theorem dp_eq_imp_coords_eq {k : ℕ} {r : Fin k → ℤ} {h : TwoModGraph}
    (hd : h.durfee = k)
    (hr : ∀ i : Fin k, h.succRank2Mod (i.cast hd.symm) = r i) :
    ∀ m ≤ k,
      graphOddSign h (m + 1) = optOddSign k r (m + 1) →
      (∑ j ∈ Finset.Icc 1 m,
          2 * (j : ℤ) * ((h.rightEvenMult j : ℤ) + h.bottomEvenMult j) =
        minCostDP (rExtend r) m (optOddSign k r (m + 1))) →
      ∀ j ∈ Finset.Icc 1 m,
        graphOddSign h j = optOddSign k r j ∧
          h.rightEvenMult j = (minBasisOfRankVector k r).rightEvenMult j ∧
          h.bottomEvenMult j = (minBasisOfRankVector k r).bottomEvenMult j := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ j hj
    rw [Finset.mem_Icc] at hj; omega
  | succ m ih =>
    intro hmk hso hsum_eq
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)] at hsum_eq
    have h1m : 1 ≤ m + 1 := by omega
    have hev := graph_evenDiff_eq hd hr (j := m + 1) h1m hmk
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub, hso] at hev
    have hmod := graphOddSign_mod_two hd hr (m + 1) h1m (by omega)
    rw [hsub] at hmod
    have hs_mod := optOddSign_mod_two r (j := m + 2) (by omega) (by omega)
    have hsub2 : m + 2 - 1 = m + 1 := by omega
    rw [hsub2] at hs_mod
    have hgo_bd : graphOddSign h (m + 1) = -1 ∨ graphOddSign h (m + 1) = 0 ∨
        graphOddSign h (m + 1) = 1 := by
      have hc : 1 ≤ m + 1 ∧ m + 1 ≤ h.durfee := ⟨by omega, by omega⟩
      simp only [graphOddSign, hc, and_self, ↓reduceIte]
      cases h.rightOdd (m + 1) <;> cases h.bottomOdd (m + 1) <;> simp
    have hprev_le := dp_le_graph_evenSum hd hr m (by omega)
    have hstep_opt := optOddSign_step r h1m hmk
    rw [hsub] at hstep_opt
    dsimp only at hstep_opt
    have hlevel_o : graphOddSign h (m + 1) = optOddSign k r (m + 1) := by
      by_cases heven : rExtend r m % 2 = 0
      · simp only [heven, ↓reduceIte] at hstep_opt
        rcases hgo_bd with h0 | h0 | h0 <;> omega
      · simp only [heven, ↓reduceIte] at hstep_opt
        have hgap := minCostDP_branch_gap (j := m) (s := optOddSign k r (m + 2)) heven hs_mod
        dsimp only at hgap
        by_cases hpos : 0 < rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 2)
        · simp only [hpos, ↓reduceIte] at hstep_opt
          rw [hstep_opt]
          rcases hgo_bd with hgo | hgo | hgo
          · exfalso
            rw [hgo] at hprev_le hev
            have h1 : |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 2) + 1| ≤
                2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
              have heq : rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 2) + 1 =
                  2 * ((h.rightEvenMult (m + 1) : ℤ) - h.bottomEvenMult (m + 1)) := by linarith
              rw [heq, abs_le]; omega
            have ht : ((m + 1 : ℕ) : ℤ) *
                |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 2) + 1| ≤
                2 * ((m + 1 : ℕ) : ℤ) *
                  ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
              calc _ ≤ ((m + 1 : ℕ) : ℤ) *
                  (2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1))) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = _ := by ring
            have ⟨heq_dp, hstrict⟩ := hgap.1 hpos
            rw [heq_dp] at hsum_eq
            linarith
          · omega
          · exact hgo
        · simp only [hpos, ↓reduceIte] at hstep_opt
          rw [hstep_opt]
          rcases hgo_bd with hgo | hgo | hgo
          · exact hgo
          · omega
          · exfalso
            rw [hgo] at hprev_le hev
            have h1 : |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 2) - 1| ≤
                2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
              have heq : rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 2) - 1 =
                  2 * ((h.rightEvenMult (m + 1) : ℤ) - h.bottomEvenMult (m + 1)) := by linarith
              rw [heq, abs_le]; omega
            have ht : ((m + 1 : ℕ) : ℤ) *
                |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 2) - 1| ≤
                2 * ((m + 1 : ℕ) : ℤ) *
                  ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
              calc _ ≤ ((m + 1 : ℕ) : ℤ) *
                  (2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1))) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = _ := by ring
            have ⟨heq_dp, hstrict⟩ := hgap.2 hpos
            rw [heq_dp] at hsum_eq
            linarith
    have hdp_split : minCostDP (rExtend r) (m + 1) (optOddSign k r (m + 2)) =
        ((m + 1 : ℕ) : ℤ) *
          |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 1) -
            optOddSign k r (m + 2)| +
        minCostDP (rExtend r) m (optOddSign k r (m + 1)) := by
      have hmin_sum := minBasis_evenSum_eq_dp k r (m + 1) hmk
      have hmin_prev := minBasis_evenSum_eq_dp k r m (by omega)
      rw [hIcc, Finset.sum_insert (by simp), hmin_prev] at hmin_sum
      have hev_μ : 2 * ((((minBasisOfRankVector k r).rightEvenMult (m + 1) : ℤ) +
          (minBasisOfRankVector k r).bottomEvenMult (m + 1))) =
          |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 1) -
            optOddSign k r (m + 2)| := by
        dsimp only [minBasisOfRankVector]
        rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ h1m hmk,
          TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ h1m hmk]
        simp only [h1m, hmk, and_self, ↓reduceIte]
        have h2 := two_mul_optEvenDiff r h1m hmk
        rw [hsub] at h2
        rw [← h2]
        rcases le_total 0 (optEvenDiff k r (m + 1)) with hge | hle
        · rw [abs_of_nonneg (by omega)]; omega
        · rw [abs_of_nonpos (by omega)]; omega
      have hmul : 2 * ((m + 1 : ℕ) : ℤ) *
          ((((minBasisOfRankVector k r).rightEvenMult (m + 1) : ℤ) +
            (minBasisOfRankVector k r).bottomEvenMult (m + 1))) =
          ((m + 1 : ℕ) : ℤ) *
            |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 1) -
              optOddSign k r (m + 2)| := by
        calc 2 * ((m + 1 : ℕ) : ℤ) *
              ((((minBasisOfRankVector k r).rightEvenMult (m + 1) : ℤ) +
                (minBasisOfRankVector k r).bottomEvenMult (m + 1)))
            = ((m + 1 : ℕ) : ℤ) *
                (2 * ((((minBasisOfRankVector k r).rightEvenMult (m + 1) : ℤ) +
                  (minBasisOfRankVector k r).bottomEvenMult (m + 1)))) := by ring
          _ = _ := by rw [hev_μ]
      linarith
    rw [hdp_split] at hsum_eq
    rw [hlevel_o] at hprev_le hev
    have h1 : |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 1) -
        optOddSign k r (m + 2)| ≤
        2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
      rw [← hev, abs_le]; omega
    have ht_ge : ((m + 1 : ℕ) : ℤ) *
        |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 1) -
          optOddSign k r (m + 2)| ≤
        2 * ((m + 1 : ℕ) : ℤ) *
          ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) := by
      calc _ ≤ ((m + 1 : ℕ) : ℤ) *
          (2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hprev_eq : ∑ j ∈ Finset.Icc 1 m,
        2 * (j : ℤ) * ((h.rightEvenMult j : ℤ) + h.bottomEvenMult j) =
        minCostDP (rExtend r) m (optOddSign k r (m + 1)) := by linarith
    have ht_eq : 2 * ((m + 1 : ℕ) : ℤ) *
        ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) =
        ((m + 1 : ℕ) : ℤ) *
          |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 1) -
            optOddSign k r (m + 2)| := by linarith
    have hsum_ev_eq : 2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) =
        |2 * optEvenDiff k r (m + 1)| := by
      have h2 := two_mul_optEvenDiff r h1m hmk
      rw [hsub] at h2
      have hpos_m1 : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by positivity
      have hcanc : 2 * ((h.rightEvenMult (m + 1) : ℤ) + h.bottomEvenMult (m + 1)) =
          |rExtend r m - rExtend r (m + 1) - optOddSign k r (m + 1) -
            optOddSign k r (m + 2)| := by
        apply mul_left_cancel₀ (ne_of_gt hpos_m1)
        linarith
      rwa [← h2] at hcanc
    have hdiff_ev_eq : (h.rightEvenMult (m + 1) : ℤ) - h.bottomEvenMult (m + 1) =
        optEvenDiff k r (m + 1) := by
      have h2 := two_mul_optEvenDiff r h1m hmk
      rw [hsub] at h2
      linarith
    have heR_eq : h.rightEvenMult (m + 1) =
        (minBasisOfRankVector k r).rightEvenMult (m + 1) := by
      dsimp only [minBasisOfRankVector]
      rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ h1m hmk]
      simp only [h1m, hmk, and_self, ↓reduceIte]
      rcases le_total 0 (optEvenDiff k r (m + 1)) with hge | hle
      · rw [abs_of_nonneg (by omega)] at hsum_ev_eq; omega
      · rw [abs_of_nonpos (by omega)] at hsum_ev_eq; omega
    have heB_eq : h.bottomEvenMult (m + 1) =
        (minBasisOfRankVector k r).bottomEvenMult (m + 1) := by
      dsimp only [minBasisOfRankVector]
      rw [TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ h1m hmk]
      simp only [h1m, hmk, and_self, ↓reduceIte]
      rcases le_total 0 (optEvenDiff k r (m + 1)) with hge | hle
      · rw [abs_of_nonneg (by omega)] at hsum_ev_eq; omega
      · rw [abs_of_nonpos (by omega)] at hsum_ev_eq; omega
    have hih := ih (by omega) hlevel_o hprev_eq
    intro j hj
    rw [hIcc, Finset.mem_insert] at hj
    rcases hj with rfl | hj'
    · exact ⟨hlevel_o, heR_eq, heB_eq⟩
    · exact hih j hj'

/-- `minBasisOfRankVector k r` strictly minimizes `size` among all 2-modular Ferrers graphs
with successive rank vector `(k, r)`. -/
theorem size_minBasisOfRankVector_le_and_unique (k : ℕ) (r : Fin k → ℤ) (h : TwoModGraph)
    (hd : h.durfee = k)
    (hr : ∀ i : Fin k, h.succRank2Mod (i.cast hd.symm) = r i) :
    (minBasisOfRankVector k r).size ≤ h.size ∧
      (h.size ≤ (minBasisOfRankVector k r).size → h = minBasisOfRankVector k r) := by
  set μ := minBasisOfRankVector k r with hμ_def
  have hμd : μ.durfee = k := durfee_minBasisOfRankVector k r
  have hsz_h := h.size_add_durfeeOne_eq_coords
  have hsz_μ := μ.size_add_durfeeOne_eq_coords
  rw [hd] at hsz_h
  rw [hμd] at hsz_μ
  have hd1_le : (if h.durfeeOne then 1 else 0) ≤ (if μ.durfeeOne then 1 else 0) := by
    cases hh1 : h.durfeeOne
    · simp
    · obtain ⟨hhk, heRk, heBk, hoRk, hoBk⟩ := h.durfeeOne_implies_last_zero hh1
      rw [hd] at hhk heRk heBk hoRk hoBk
      have hr_last := hr ⟨k - 1, Nat.sub_lt hhk Nat.one_pos⟩
      rw [TwoModGraph.succRank2Mod_eq_coords] at hr_last
      have hsub : k - 1 + 1 = k := by omega
      have hIcc : Finset.Icc k k = {k} := Finset.Icc_self k
      simp only [Fin.val_cast, hd, hsub, hIcc, Finset.sum_singleton, heRk, heBk, hoRk, hoBk,
        Bool.false_eq_true, ↓reduceIte, sub_self, mul_zero, add_zero] at hr_last
      have hμ1 : μ.durfeeOne = true := by
        rw [hμ_def, durfeeOne_minBasisOfRankVector, decide_eq_true_eq]
        exact ⟨hhk, hr_last.symm⟩
      simp [hμ1]
  have hodd_le : ∀ j ∈ Finset.Icc 1 k,
      ((if μ.rightOdd j then 1 else 0) + (if μ.bottomOdd j then 1 else 0)) ≤
        ((if h.rightOdd j then 1 else 0) + (if h.bottomOdd j then 1 else 0)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hmod := graphOddSign_mod_two hd hr j hj.1 (by omega)
    have hstep := optOddSign_step r hj.1 hj.2
    dsimp only at hstep
    rw [hμ_def, rightOdd_minBasisOfRankVector r hj.1 hj.2,
      bottomOdd_minBasisOfRankVector r hj.1 hj.2]
    by_cases heven : rExtend r (j - 1) % 2 = 0
    · simp only [heven, ↓reduceIte] at hstep
      simp [hj.1, hj.2, hstep]
    · have hgo_ne : graphOddSign h j ≠ 0 := by omega
      have hc : 1 ≤ j ∧ j ≤ h.durfee := ⟨hj.1, by omega⟩
      simp only [graphOddSign, hc, and_self, ↓reduceIte] at hgo_ne
      rcases optOddSign_bounds k r j with ho | ho | ho
      · cases hro : h.rightOdd j <;> cases hbo : h.bottomOdd j <;>
          simp [hj.1, hj.2, ho, hro, hbo] at hgo_ne ⊢
      · simp only [heven, ↓reduceIte] at hstep
        split_ifs at hstep <;> omega
      · cases hro : h.rightOdd j <;> cases hbo : h.bottomOdd j <;>
          simp [hj.1, hj.2, ho, hro, hbo] at hgo_ne ⊢
  have heven_le :
      (∑ j ∈ Finset.Icc 1 k, 2 * j * (μ.rightEvenMult j + μ.bottomEvenMult j) : ℕ) ≤
        ∑ j ∈ Finset.Icc 1 k, 2 * j * (h.rightEvenMult j + h.bottomEvenMult j) := by
    have hZ1 := minBasis_evenSum_eq_dp k r k (le_refl k)
    have hZ2 := dp_le_graph_evenSum hd hr k (le_refl k)
    have ho_k1 : optOddSign k r (k + 1) = 0 := optOddSign_gt r (by omega)
    have hg_k1 : graphOddSign h (k + 1) = 0 := by simp [graphOddSign, hd]
    rw [ho_k1] at hZ1
    rw [hg_k1] at hZ2
    have hleZ : (∑ j ∈ Finset.Icc 1 k,
        2 * (j : ℤ) * ((μ.rightEvenMult j : ℤ) + μ.bottomEvenMult j)) ≤
        ∑ j ∈ Finset.Icc 1 k,
          2 * (j : ℤ) * ((h.rightEvenMult j : ℤ) + h.bottomEvenMult j) := by linarith
    exact_mod_cast hleZ
  have hodd_sum_le :
      ∑ j ∈ Finset.Icc 1 k,
          (2 * j - 1) * ((if μ.rightOdd j then 1 else 0) + (if μ.bottomOdd j then 1 else 0)) ≤
        ∑ j ∈ Finset.Icc 1 k,
          (2 * j - 1) * ((if h.rightOdd j then 1 else 0) + (if h.bottomOdd j then 1 else 0)) :=
    Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_left _ (hodd_le j hj)
  have hsplit_h : ∑ j ∈ Finset.Icc 1 k,
      (2 * j * (h.rightEvenMult j + h.bottomEvenMult j) +
        (2 * j - 1) * ((if h.rightOdd j then 1 else 0) + (if h.bottomOdd j then 1 else 0))) =
      (∑ j ∈ Finset.Icc 1 k, 2 * j * (h.rightEvenMult j + h.bottomEvenMult j)) +
        ∑ j ∈ Finset.Icc 1 k,
          (2 * j - 1) * ((if h.rightOdd j then 1 else 0) + (if h.bottomOdd j then 1 else 0)) :=
    Finset.sum_add_distrib
  have hsplit_μ : ∑ j ∈ Finset.Icc 1 k,
      (2 * j * (μ.rightEvenMult j + μ.bottomEvenMult j) +
        (2 * j - 1) * ((if μ.rightOdd j then 1 else 0) + (if μ.bottomOdd j then 1 else 0))) =
      (∑ j ∈ Finset.Icc 1 k, 2 * j * (μ.rightEvenMult j + μ.bottomEvenMult j)) +
        ∑ j ∈ Finset.Icc 1 k,
          (2 * j - 1) * ((if μ.rightOdd j then 1 else 0) + (if μ.bottomOdd j then 1 else 0)) :=
    Finset.sum_add_distrib
  rw [hsplit_h] at hsz_h
  rw [hsplit_μ] at hsz_μ
  have hsize_le : μ.size ≤ h.size := by omega
  refine ⟨hsize_le, fun hle_rev ↦ ?_⟩
  have hd1_eq : (if h.durfeeOne then 1 else 0) = (if μ.durfeeOne then 1 else 0) := by omega
  have heven_eq :
      ∑ j ∈ Finset.Icc 1 k, 2 * j * (h.rightEvenMult j + h.bottomEvenMult j) =
        ∑ j ∈ Finset.Icc 1 k, 2 * j * (μ.rightEvenMult j + μ.bottomEvenMult j) := by omega
  have hodd_sum_eq :
      ∑ j ∈ Finset.Icc 1 k,
          (2 * j - 1) * ((if h.rightOdd j then 1 else 0) + (if h.bottomOdd j then 1 else 0)) =
        ∑ j ∈ Finset.Icc 1 k,
          (2 * j - 1) * ((if μ.rightOdd j then 1 else 0) + (if μ.bottomOdd j then 1 else 0)) := by
    omega
  have hdp_eq :
      ∑ j ∈ Finset.Icc 1 k, 2 * (j : ℤ) * ((h.rightEvenMult j : ℤ) + h.bottomEvenMult j) =
        minCostDP (rExtend r) k (optOddSign k r (k + 1)) := by
    rw [← minBasis_evenSum_eq_dp k r k (le_refl k)]
    exact_mod_cast heven_eq
  have hg_kp1 : graphOddSign h (k + 1) = optOddSign k r (k + 1) := by
    rw [optOddSign_gt r (by omega)]; simp [graphOddSign, hd]
  have hcoords := dp_eq_imp_coords_eq hd hr k (le_refl k) hg_kp1 hdp_eq
  have hodd_each_eq : ∀ j ∈ Finset.Icc 1 k,
      (2 * j - 1) * ((if h.rightOdd j then 1 else 0) + (if h.bottomOdd j then 1 else 0)) =
        (2 * j - 1) * ((if μ.rightOdd j then 1 else 0) + (if μ.bottomOdd j then 1 else 0)) := by
    have hle_term : ∀ j ∈ Finset.Icc 1 k,
        (2 * j - 1) * ((if μ.rightOdd j then 1 else 0) + (if μ.bottomOdd j then 1 else 0)) ≤
          (2 * j - 1) * ((if h.rightOdd j then 1 else 0) + (if h.bottomOdd j then 1 else 0)) :=
      fun j hj ↦ Nat.mul_le_mul_left _ (hodd_le j hj)
    intro j hj
    by_contra hne
    have hlt : (2 * j - 1) *
        ((if μ.rightOdd j then 1 else 0) + (if μ.bottomOdd j then 1 else 0)) <
        (2 * j - 1) *
          ((if h.rightOdd j then 1 else 0) + (if h.bottomOdd j then 1 else 0)) :=
      lt_of_le_of_ne (hle_term j hj) (Ne.symm hne)
    have hsum_lt := Finset.sum_lt_sum hle_term ⟨j, hj, hlt⟩
    omega
  apply TwoModGraph.ext_coords (hd.trans hμd.symm)
  · cases hd_h : h.durfeeOne <;> cases hd_μ : μ.durfeeOne <;>
      simp only [hd_h, hd_μ, Bool.false_eq_true, ↓reduceIte] at hd1_eq <;>
      first | rfl | omega
  · intro j hj
    rw [hd] at hj
    exact (hcoords j hj).2.1
  · intro j hj
    rw [hd] at hj
    exact (hcoords j hj).2.2
  · intro j hj
    rw [hd] at hj
    have ho_eq := (hcoords j hj).1
    have hsum_o := hodd_each_eq j hj
    rw [Finset.mem_Icc] at hj
    have hpos_2j : 0 < 2 * j - 1 := by omega
    have hsum_o' := Nat.eq_of_mul_eq_mul_left hpos_2j hsum_o
    have hc : 1 ≤ j ∧ j ≤ h.durfee := ⟨hj.1, by omega⟩
    simp only [graphOddSign, hc, and_self, ↓reduceIte] at ho_eq
    rw [hμ_def, rightOdd_minBasisOfRankVector r hj.1 hj.2,
      bottomOdd_minBasisOfRankVector r hj.1 hj.2] at hsum_o'
    rw [rightOdd_minBasisOfRankVector r hj.1 hj.2]
    rcases optOddSign_bounds k r j with ho | ho | ho <;>
      cases hro : h.rightOdd j <;> cases hbo : h.bottomOdd j <;>
      simp [hj.1, hj.2, ho, hro, hbo] at ho_eq hsum_o' ⊢
  · intro j hj
    rw [hd] at hj
    have ho_eq := (hcoords j hj).1
    have hsum_o := hodd_each_eq j hj
    rw [Finset.mem_Icc] at hj
    have hpos_2j : 0 < 2 * j - 1 := by omega
    have hsum_o' := Nat.eq_of_mul_eq_mul_left hpos_2j hsum_o
    have hc : 1 ≤ j ∧ j ≤ h.durfee := ⟨hj.1, by omega⟩
    simp only [graphOddSign, hc, and_self, ↓reduceIte] at ho_eq
    rw [hμ_def, rightOdd_minBasisOfRankVector r hj.1 hj.2,
      bottomOdd_minBasisOfRankVector r hj.1 hj.2] at hsum_o'
    rw [bottomOdd_minBasisOfRankVector r hj.1 hj.2]
    rcases optOddSign_bounds k r j with ho | ho | ho <;>
      cases hro : h.rightOdd j <;> cases hbo : h.bottomOdd j <;>
      simp [hj.1, hj.2, ho, hro, hbo] at ho_eq hsum_o' ⊢

/-- Given any integer vector `r : Fin k → ℤ`, there exists a unique minimal basis 2-modular
Ferrers graph (equivalently, minimal basis partition in $P_{o,d}$) whose successive rank vector
is `r`. -/
theorem theorem_9 (k : ℕ) (r : Fin k → ℤ) :
    ∃! g : TwoModGraph,
      g.IsMinBasis2Mod ∧
        ∃ hd : g.durfee = k, ∀ i : Fin k, g.succRank2Mod (i.cast hd.symm) = r i := by
  let μ := minBasisOfRankVector k r
  have hμd : μ.durfee = k := durfee_minBasisOfRankVector k r
  have hμr : ∀ i : Fin k, μ.succRank2Mod (i.cast hμd.symm) = r i :=
    succRank2Mod_minBasisOfRankVector k r
  have hμmin : μ.IsMinBasis2Mod := by
    rw [TwoModGraph.isMinBasis2Mod_iff]
    intro h hsame
    rw [TwoModGraph.sameSuccRank2Mod_iff] at hsame
    obtain ⟨hdh, hrh⟩ := hsame
    have hd' : h.durfee = k := hdh.trans hμd
    have hr' : ∀ i : Fin k, h.succRank2Mod (i.cast hd'.symm) = r i := fun i ↦ by
      have hc : i.cast hd'.symm = (i.cast hμd.symm).cast hdh.symm := rfl
      rw [hc, hrh, hμr]
    exact (size_minBasisOfRankVector_le_and_unique k r h hd' hr').1
  refine ⟨μ, ⟨hμmin, hμd, hμr⟩, ?_⟩
  rintro g ⟨hgmin, hgd, hgr⟩
  have hsame_rev : g.SameSuccRank2Mod μ := by
    rw [TwoModGraph.sameSuccRank2Mod_iff]
    refine ⟨hμd.trans hgd.symm, fun i ↦ ?_⟩
    have hc : i.cast (hμd.trans hgd.symm).symm = (i.cast hgd).cast hμd.symm := rfl
    rw [hc, hμr, ← hgr (i.cast hgd)]
    rfl
  have hle : g.size ≤ μ.size := ((TwoModGraph.isMinBasis2Mod_iff _).mp hgmin) μ hsame_rev
  exact (size_minBasisOfRankVector_le_and_unique k r g hgd hgr).2 hle

/-- A 2-modular Ferrers graph is a minimal basis partition (`IsMinBasis2Mod`) if and only if no
row below the Durfee square equals in length a column to the right of the Durfee square and the
bottom-right Durfee entry is `1` whenever the last successive rank is `0` (`minBasis2ModChar`). -/
theorem theorem_10 (g : TwoModGraph) :
    g.IsMinBasis2Mod ↔ g.minBasis2ModChar := by
  constructor
  · intro hg
    let μ := minBasisOfRankVector g.durfee g.succRank2Mod
    have hμd : μ.durfee = g.durfee := durfee_minBasisOfRankVector _ _
    have hμr := succRank2Mod_minBasisOfRankVector g.durfee g.succRank2Mod
    have hsame : g.SameSuccRank2Mod μ := (TwoModGraph.sameSuccRank2Mod_iff _ _).mpr ⟨hμd, hμr⟩
    have hle : g.size ≤ μ.size := ((TwoModGraph.isMinBasis2Mod_iff _).mp hg) μ hsame
    have heq : g = μ :=
      (size_minBasisOfRankVector_le_and_unique g.durfee g.succRank2Mod g rfl (fun _ ↦ rfl)).2 hle
    rw [heq]
    exact minBasis2ModChar_minBasisOfRankVector _ _
  · intro hchar
    suffices g = minBasisOfRankVector g.durfee g.succRank2Mod by
      rw [this]
      obtain ⟨g₀, ⟨hg₀min, hg₀d, hg₀r⟩, huniq⟩ := theorem_9 g.durfee g.succRank2Mod
      have hμ_eq : minBasisOfRankVector g.durfee g.succRank2Mod = g₀ :=
        huniq _ ⟨by
          rw [TwoModGraph.isMinBasis2Mod_iff]
          intro h hsame
          rw [TwoModGraph.sameSuccRank2Mod_iff] at hsame
          obtain ⟨hdh, hrh⟩ := hsame
          have hd' : h.durfee = g.durfee :=
            hdh.trans (durfee_minBasisOfRankVector g.durfee g.succRank2Mod)
          have hr' : ∀ i : Fin g.durfee, h.succRank2Mod (i.cast hd'.symm) = g.succRank2Mod i :=
            fun i ↦ by
              have hc : i.cast hd'.symm =
                (i.cast (durfee_minBasisOfRankVector g.durfee g.succRank2Mod).symm).cast hdh.symm :=
                rfl
              rw [hc, hrh, succRank2Mod_minBasisOfRankVector]
          exact (size_minBasisOfRankVector_le_and_unique g.durfee g.succRank2Mod h hd' hr').1,
          durfee_minBasisOfRankVector g.durfee g.succRank2Mod,
          succRank2Mod_minBasisOfRankVector g.durfee g.succRank2Mod⟩
      rwa [hμ_eq]
    rw [TwoModGraph.minBasis2ModChar_iff] at hchar
    obtain ⟨hbchar, hcorner⟩ := hchar
    have hb_mult : ∀ j ∈ Finset.Icc 1 g.durfee,
        rightColMult g.diagram j = 0 ∨ bottomRowMult g.diagram j = 0 := by
      intro j _
      exact basisChar_mult_zero ((isBasisDiagram_iff_basisChar g.diagram).mpr hbchar) j
    have ho_eq_all : ∀ m ≤ g.durfee,
        graphOddSign g (g.durfee + 1 - m) =
          optOddSign g.durfee g.succRank2Mod (g.durfee + 1 - m) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [graphOddSign, optOddSign]
      | succ m ih =>
        intro hmk
        let j := g.durfee - m
        have hj1 : 1 ≤ j := by omega
        have hj2 : j ≤ g.durfee := by omega
        have hprev : graphOddSign g (j + 1) = optOddSign g.durfee g.succRank2Mod (j + 1) := by
          have hsub : g.durfee + 1 - m = j + 1 := by omega
          simpa [hsub] using ih (by omega)
        have hsub_cur : g.durfee + 1 - (m + 1) = j := by omega
        rw [hsub_cur]
        have hev := graph_evenDiff_eq (k := g.durfee) (r := g.succRank2Mod) rfl (fun _ ↦ rfl)
          hj1 hj2
        rw [hprev] at hev
        have hmod := graphOddSign_mod_two (k := g.durfee) (r := g.succRank2Mod) rfl (fun _ ↦ rfl)
          j hj1 (by omega)
        have hstep := optOddSign_step g.succRank2Mod hj1 hj2
        dsimp only at hstep
        have hdisj := hb_mult j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
        have hR := g.rightColMult_eq_even_add_odd j
        have hB := g.bottomRowMult_eq_even_add_odd j
        have hc : 1 ≤ j ∧ j ≤ g.durfee := ⟨hj1, hj2⟩
        by_cases heven : rExtend g.succRank2Mod (j - 1) % 2 = 0
        · simp only [heven, ↓reduceIte] at hstep
          rw [hstep]
          have hgo_even : graphOddSign g j % 2 = 0 := by omega
          simp only [graphOddSign, hc, and_self, ↓reduceIte] at hgo_even ⊢
          cases hro : g.rightOdd j <;> cases hbo : g.bottomOdd j
          · simp
          · simp [hro, hbo] at hgo_even
          · simp [hro, hbo] at hgo_even
          · simp [hro] at hR; simp [hbo] at hB
            rcases hdisj with h0 | h0 <;> omega
        · simp only [heven, ↓reduceIte] at hstep
          have hgo_odd : graphOddSign g j % 2 ≠ 0 := by omega
          simp only [graphOddSign, hc, and_self, ↓reduceIte] at hgo_odd hev ⊢
          cases hro : g.rightOdd j <;> cases hbo : g.bottomOdd j
          · simp [hro, hbo] at hgo_odd
          · rw [hro, hbo] at hev
            simp only [Bool.false_eq_true, ↓reduceIte, zero_sub] at hev ⊢
            simp only [hbo, ↓reduceIte] at hB
            have heR0 : g.rightEvenMult j = 0 := by rcases hdisj with h0 | h0 <;> omega
            rw [heR0] at hev
            have hnot_pos : ¬ (0 < rExtend g.succRank2Mod (j - 1) - rExtend g.succRank2Mod j -
                optOddSign g.durfee g.succRank2Mod (j + 1)) := by omega
            simp only [hnot_pos, ↓reduceIte] at hstep
            exact hstep.symm
          · rw [hro, hbo] at hev
            simp only [↓reduceIte, Bool.false_eq_true, sub_zero] at hev ⊢
            simp only [hro, ↓reduceIte] at hR
            have heB0 : g.bottomEvenMult j = 0 := by rcases hdisj with h0 | h0 <;> omega
            rw [heB0] at hev
            have hpos : 0 < rExtend g.succRank2Mod (j - 1) - rExtend g.succRank2Mod j -
                optOddSign g.durfee g.succRank2Mod (j + 1) := by omega
            simp only [hpos, ↓reduceIte] at hstep
            exact hstep.symm
          · simp [hro, hbo] at hgo_odd
    have ho_j : ∀ j ∈ Finset.Icc 1 g.durfee,
        graphOddSign g j = optOddSign g.durfee g.succRank2Mod j := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have h := ho_eq_all (g.durfee + 1 - j) (by omega)
      have hsub : g.durfee + 1 - (g.durfee + 1 - j) = j := by omega
      rwa [hsub] at h
    apply TwoModGraph.ext_coords (durfee_minBasisOfRankVector g.durfee g.succRank2Mod).symm
    · rw [Bool.eq_iff_iff, g.durfeeOne_eq_true, durfeeOne_minBasisOfRankVector, decide_eq_true_eq]
      constructor
      · rintro ⟨hk, hone⟩
        have hlast := g.durfeeOne_implies_last_zero ((g.durfeeOne_eq_true).mpr ⟨hk, hone⟩)
        refine ⟨hk, ?_⟩
        rw [TwoModGraph.succRank2Mod_eq_coords]
        have hsub : (⟨g.durfee - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin g.durfee).1 + 1 =
            g.durfee := by dsimp only; omega
        have hIcc : Finset.Icc g.durfee g.durfee = {g.durfee} := Finset.Icc_self g.durfee
        simp only [hsub, hIcc, Finset.sum_singleton, hlast.2.1, hlast.2.2.1,
          hlast.2.2.2.1, hlast.2.2.2.2, Bool.false_eq_true, ↓reduceIte]
        ring
      · rintro ⟨hk, hr0⟩
        exact ⟨hk, hcorner hk hr0⟩
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hev := graph_evenDiff_eq (k := g.durfee) (r := g.succRank2Mod) rfl (fun _ ↦ rfl)
        hj'.1 hj'.2
      have ho1 := ho_j j hj
      have ho2 : graphOddSign g (j + 1) = optOddSign g.durfee g.succRank2Mod (j + 1) := by
        by_cases hlt : j < g.durfee
        · exact ho_j (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · have hjk : j = g.durfee := by omega
          subst hjk
          rw [optOddSign_gt g.succRank2Mod (by omega)]; simp [graphOddSign]
      rw [ho1, ho2, ← two_mul_optEvenDiff g.succRank2Mod hj'.1 hj'.2] at hev
      have hdisj := hb_mult j hj
      have hR := g.rightColMult_eq_even_add_odd j
      have hB := g.bottomRowMult_eq_even_add_odd j
      rw [rightEvenMult_minBasisOfRankVector g.succRank2Mod hj'.1 hj'.2]
      simp only [hj'.1, hj'.2, and_self, ↓reduceIte]
      rcases hdisj with h0 | h0 <;> omega
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hev := graph_evenDiff_eq (k := g.durfee) (r := g.succRank2Mod) rfl (fun _ ↦ rfl)
        hj'.1 hj'.2
      have ho1 := ho_j j hj
      have ho2 : graphOddSign g (j + 1) = optOddSign g.durfee g.succRank2Mod (j + 1) := by
        by_cases hlt : j < g.durfee
        · exact ho_j (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · have hjk : j = g.durfee := by omega
          subst hjk
          rw [optOddSign_gt g.succRank2Mod (by omega)]; simp [graphOddSign]
      rw [ho1, ho2, ← two_mul_optEvenDiff g.succRank2Mod hj'.1 hj'.2] at hev
      have hdisj := hb_mult j hj
      have hR := g.rightColMult_eq_even_add_odd j
      have hB := g.bottomRowMult_eq_even_add_odd j
      rw [bottomEvenMult_minBasisOfRankVector g.succRank2Mod hj'.1 hj'.2]
      simp only [hj'.1, hj'.2, and_self, ↓reduceIte]
      rcases hdisj with h0 | h0 <;> omega
    · intro j hj
      have ho1 := ho_j j hj
      have hdisj := hb_mult j hj
      have hR := g.rightColMult_eq_even_add_odd j
      have hB := g.bottomRowMult_eq_even_add_odd j
      have hj' := Finset.mem_Icc.mp hj
      simp only [graphOddSign, hj'.1, hj'.2, and_self, ↓reduceIte] at ho1
      rw [rightOdd_minBasisOfRankVector g.succRank2Mod hj'.1 hj'.2]
      cases hro : g.rightOdd j <;> cases hbo : g.bottomOdd j
      · simp [hro, hbo] at ho1; simp [hj'.1, hj'.2, ← ho1]
      · simp [hro, hbo] at ho1; simp [hj'.1, hj'.2, ← ho1]
      · simp [hro, hbo] at ho1; simp [hj'.1, hj'.2, ← ho1]
      · simp [hro] at hR; simp [hbo] at hB
        rcases hdisj with h0 | h0 <;> omega
    · intro j hj
      have ho1 := ho_j j hj
      have hdisj := hb_mult j hj
      have hR := g.rightColMult_eq_even_add_odd j
      have hB := g.bottomRowMult_eq_even_add_odd j
      have hj' := Finset.mem_Icc.mp hj
      simp only [graphOddSign, hj'.1, hj'.2, and_self, ↓reduceIte] at ho1
      rw [bottomOdd_minBasisOfRankVector g.succRank2Mod hj'.1 hj'.2]
      cases hro : g.rightOdd j <;> cases hbo : g.bottomOdd j
      · simp [hro, hbo] at ho1; simp [hj'.1, hj'.2, ← ho1]
      · simp [hro, hbo] at ho1; simp [hj'.1, hj'.2, ← ho1]
      · simp [hro, hbo] at ho1; simp [hj'.1, hj'.2, ← ho1]
      · simp [hro] at hR; simp [hbo] at hB
        rcases hdisj with h0 | h0 <;> omega

/-- Decidability of `TwoModGraph.IsMinBasis2Mod`. -/
instance TwoModGraph.instDecidableIsMinBasis2Mod (g : TwoModGraph) :
    Decidable g.IsMinBasis2Mod :=
  decidable_of_iff g.minBasis2ModChar (theorem_10 g).symm

/-! ### Minimal-Basis Counting Functions Defined Directly via `IsMinBasis2Mod` -/

/-- Number $b_m(n)$ of minimal basis partitions of $n$ in $P_{o,d}$. -/
def minBasis2ModCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦
    ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsMinBasis2Mod).card

theorem minBasis2ModCount_def (n : ℕ) :
    minBasis2ModCount n =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsMinBasis2Mod).card := by
  rfl

/-- Number $b_m(n; j)$ of minimal basis partitions of $n$ in $P_{o,d}$ with $\ell$-signature $j$. -/
def minBasis2ModLSigCount (n j : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦
    ∃ hp : IsOddDistinct p,
      (twoModOfOddDistinct p hp).IsMinBasis2Mod ∧
        (twoModOfOddDistinct p hp).lsig2Mod = j).card

theorem minBasis2ModLSigCount_def (n j : ℕ) :
    minBasis2ModLSigCount n j =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        ∃ hp : IsOddDistinct p,
          (twoModOfOddDistinct p hp).IsMinBasis2Mod ∧
            (twoModOfOddDistinct p hp).lsig2Mod = j).card := by
  rfl

/-- Number $M_e(n)$ of minimal basis partitions of $n$ in $P_{o,d}$ of even $\ell$-signature. -/
def minBasisEvenCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦
    ∃ hp : IsOddDistinct p,
      (twoModOfOddDistinct p hp).IsMinBasis2Mod ∧
        Even (twoModOfOddDistinct p hp).lsig2Mod).card

theorem minBasisEvenCount_def (n : ℕ) :
    minBasisEvenCount n =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        ∃ hp : IsOddDistinct p,
          (twoModOfOddDistinct p hp).IsMinBasis2Mod ∧
            Even (twoModOfOddDistinct p hp).lsig2Mod).card := by
  rfl

/-- Number $M_o(n)$ of minimal basis partitions of $n$ in $P_{o,d}$ of odd $\ell$-signature. -/
def minBasisOddCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦
    ∃ hp : IsOddDistinct p,
      (twoModOfOddDistinct p hp).IsMinBasis2Mod ∧
        Odd (twoModOfOddDistinct p hp).lsig2Mod).card

theorem minBasisOddCount_def (n : ℕ) :
    minBasisOddCount n =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        ∃ hp : IsOddDistinct p,
          (twoModOfOddDistinct p hp).IsMinBasis2Mod ∧
            Odd (twoModOfOddDistinct p hp).lsig2Mod).card := by
  rfl

/-! ### Inclusion in Basis Partitions and Counterexample to the Converse -/

/-- Every minimal basis partition in $P_{o,d}$ is a basis partition in $P_{o,d}$. -/
theorem TwoModGraph.IsMinBasis2Mod.isBasis2Mod {g : TwoModGraph} (hg : g.IsMinBasis2Mod) :
    g.IsBasis2Mod := by
  have hchar := (theorem_10 g).mp hg
  rw [TwoModGraph.minBasis2ModChar_iff] at hchar
  rw [TwoModGraph.isBasis2Mod_iff_coords]
  intro j hj
  have hdisj := basisChar_mult_zero ((isBasisDiagram_iff_basisChar g.diagram).mpr hchar.1) j
  have hR := g.rightColMult_eq_even_add_odd j
  have hB := g.bottomRowMult_eq_even_add_odd j
  refine ⟨?_, ?_⟩
  · rcases hdisj with h0 | h0 <;> omega
  · cases hro : g.rightOdd j <;> cases hbo : g.bottomOdd j
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [hro] at hR; simp [hbo] at hB
      rcases hdisj with h0 | h0 <;> omega

/-- Not every basis partition in $P_{o,d}$ is a minimal basis partition: the 2-modular graph with
a $2 \times 2$ Durfee square of twos, one right-arm column $(2, 2)$ of size $4$, and one bottom-leg
row $(2, 1)$ of size $3$ (representing the partition $(6, 6, 3)$ of $15$) satisfies `IsBasis2Mod`
but not `IsMinBasis2Mod`. -/
theorem remark_1_not_converse :
    ∃ g : TwoModGraph, g.IsBasis2Mod ∧ ¬ g.IsMinBasis2Mod := by
  let g := TwoModGraph.ofCoords 2 false
    (fun j ↦ if j = 2 then 1 else 0)
    (fun _ ↦ 0)
    (fun _ ↦ false)
    (fun j ↦ decide (j = 2))
    (fun h ↦ Bool.noConfusion h)
  refine ⟨g, ?_, ?_⟩
  · rw [TwoModGraph.isBasis2Mod_iff_coords]
    intro j hj
    rw [TwoModGraph.durfee_ofCoords, Finset.mem_Icc] at hj
    rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2,
      TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2,
      TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2]
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  · rw [theorem_10, TwoModGraph.minBasis2ModChar_iff]
    rintro ⟨hb, _⟩
    have hdisj := basisChar_mult_zero ((isBasisDiagram_iff_basisChar g.diagram).mpr hb) 2
    have hR := g.rightColMult_eq_even_add_odd 2
    have hB := g.bottomRowMult_eq_even_add_odd 2
    have heR2 : g.rightEvenMult 2 = 1 := by
      dsimp only [g]
      rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ (by omega) (le_refl 2)]
      rfl
    have hbo2 : g.bottomOdd 2 = true := by
      dsimp only [g]
      rw [TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ (by omega) (le_refl 2)]
      rfl
    rw [heR2] at hR
    rw [hbo2] at hB
    simp only [↓reduceIte] at hB
    rcases hdisj with h0 | h0 <;> omega


end Papers.arxiv_2507_14734
