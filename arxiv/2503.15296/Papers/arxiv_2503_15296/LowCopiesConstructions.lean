module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Tian Li, Po-Wen Yang, "Constructing the
   antimagic labelings for double stars union paths on three vertices", arXiv:2503.15296 (v1),
   https://arxiv.org/abs/2503.15296v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15296.DoubleStarPartition
public import Papers.arxiv_2503_15296.SubsetSums

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Antimagic Labelings for $S_{a,b} + c P_3$ in the Low-Copies Regime $c \le 2m + 1$

Constructs explicit antimagic edge labelings under standard Lean axioms for the disjoint union
$S_{a,b} + c P_3$ across all low-copy regimes $0 \le c \le 2m + 1$ ($m = a + b + 1$,
$1 \le a \le b$, $c \le \tau_0(m)$), formalizing the first three construction bullets of Section 3
of Wei-Tian Li and Po-Wen Yang, *Constructing the antimagic labelings for double stars union paths
on three vertices* (`arXiv:2503.15296v1`).

## Main declarations

- **Base case $c = 0$**: `isAntimagic_doubleStar_unionThreePaths_zero`, `isAntimagic_doubleStar`.
- **Small path counts $1 \le c \le 2$**: `isAntimagic_doubleStar_unionThreePaths_one`,
  `isAntimagic_doubleStar_unionThreePaths_two`.
- **Intermediate path counts $3 \le c \le 5$**: `isAntimagic_doubleStar_unionThreePaths_three`,
  `isAntimagic_doubleStar_unionThreePaths_four`, `isAntimagic_doubleStar_unionThreePaths_five`.
- **Pairing regime $6 \le c \le 2m + 1$**:
  `isAntimagic_doubleStar_unionThreePaths_of_six_le_le_two_mul_add_one`.
- **Combined $c \le 2m + 1$ theorem**:
  `isAntimagic_doubleStar_unionThreePaths_of_le_two_mul_add_one`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`lines 505–759`):
- First bullet (`1 ≤ c ≤ 2`, `lines 515–539`): `isAntimagic_doubleStar_unionThreePaths_one`,
  `isAntimagic_doubleStar_unionThreePaths_two`. Note that `line 525` writes $[a+2, k]$ as a
  display typo for $[a+2, k-2]$ (since $\{1, k-1\}$ and $\{k\}$ are assigned directly above it).
- Second bullet (`3 ≤ c ≤ 5`, `lines 541–590`): `isAntimagic_doubleStar_unionThreePaths_three`,
  `isAntimagic_doubleStar_unionThreePaths_four`, `isAntimagic_doubleStar_unionThreePaths_five`.
- Third bullet (`6 ≤ c ≤ 2m + 1`, `lines 656–758`):
  `isAntimagic_doubleStar_unionThreePaths_of_six_le_le_two_mul_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15296

/-! ### 1. Combinatorial and Quadratic Bound Helpers -/

private lemma sum_lt_sum_of_forall_lt {A B : Finset ℕ} (hA : A.Nonempty)
    (hcard : A.card ≤ B.card) (hlt : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    ∑ x ∈ A, x < ∑ y ∈ B, y := by
  have hA_pos : 0 < A.card := Finset.card_pos.mpr hA
  have hB : B.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hA_pos hcard)
  let mA := A.max' hA
  let mB := B.min' hB
  have hmAB : mA < mB := hlt mA (A.max'_mem hA) mB (B.min'_mem hB)
  have h1 : ∑ x ∈ A, x ≤ A.card * mA := by
    simpa only [Nat.nsmul_eq_mul, id_eq] using
      Finset.sum_le_card_nsmul A id mA (fun x hx ↦ A.le_max' x hx)
  have h2 : A.card * mA < A.card * mB := Nat.mul_lt_mul_of_pos_left hmAB hA_pos
  have h3 : A.card * mB ≤ B.card * mB := Nat.mul_le_mul_right mB hcard
  have h4 : B.card * mB ≤ ∑ y ∈ B, y := by
    simpa only [Nat.nsmul_eq_mul, id_eq] using
      Finset.card_nsmul_le_sum B id mB (fun y hy ↦ B.min'_le y hy)
  omega

private lemma sum_le_sum_of_forall_lt {A B : Finset ℕ}
    (hcard : A.card ≤ B.card) (hlt : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    ∑ x ∈ A, x ≤ ∑ y ∈ B, y := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · exact (sum_lt_sum_of_forall_lt hA hcard hlt).le

private lemma four_le_of_three_le_le_tauZero {m c : ℕ}
    (hc : 3 ≤ c) (hc_quad : (c : ℤ) ≤ tauZero m) : 4 ≤ m := by
  by_contra hm
  have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
  have hsqrt : Real.sqrt 2 < 5 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hmul : (1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2) ≤ (1 + Real.sqrt 2) * (3 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hub : (1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2) < ((4 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hfl : ⌊(1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2)⌋ < 4 := Int.floor_lt.mpr hub
  rw [tauZero_def] at hc_quad
  omega

private lemma five_le_of_six_le_le_tauZero {m c : ℕ}
    (hc : 6 ≤ c) (hc_quad : (c : ℤ) ≤ tauZero m) : 5 ≤ m := by
  by_contra hm
  have hm4 : (m : ℝ) ≤ 4 := by exact_mod_cast (show m ≤ 4 by omega)
  have hsqrt : Real.sqrt 2 < 9 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hmul : (1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2) ≤ (1 + Real.sqrt 2) * (5 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hub : (1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2) < ((7 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hfl : ⌊(1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2)⌋ < 7 := Int.floor_lt.mpr hub
  rw [tauZero_def] at hc_quad
  omega

/-! ### 2. Base Case $c = 0$ and Small Regimes $1 \le c \le 2$ -/

/-- For `1 ≤ a ≤ b`, `unionThreePaths (SimpleGraph.doubleStar a b) 0` is antimagic. -/
theorem isAntimagic_doubleStar_unionThreePaths_zero {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (unionThreePaths (SimpleGraph.doubleStar a b) 0).IsAntimagic := by
  let m := a + b + 1
  let EA := Finset.Icc 1 a
  let EB := Finset.Icc (a + 1) (a + b)
  have hEA : EA.card = a := by rw [Nat.card_Icc]; omega
  have hEB : EB.card = b := by rw [Nat.card_Icc]; omega
  have hunion : insert m (EA ∪ EB ∪ Finset.univ.biUnion Fin.elim0) =
      Finset.Icc 1 (a + b + 1 + 2 * 0) := by
    ext x
    simp only [m, EA, EB, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc,
      Finset.univ_eq_empty, Finset.biUnion_empty, Finset.notMem_empty, or_false]
    omega
  have h1_mem : 1 ∈ EA := Finset.mem_Icc.mpr ⟨le_rfl, ha⟩
  have hEA_pos : 1 ≤ ∑ x ∈ EA, x :=
    Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) h1_mem
  have hsum_lt : ∑ x ∈ EA, x < ∑ x ∈ EB, x := by
    refine sum_lt_sum_of_forall_lt ⟨1, h1_mem⟩ (by omega) fun x hx y hy ↦ ?_
    rw [Finset.mem_Icc] at hx hy
    omega
  refine isAntimagic_of_partition_weights m EA EB Fin.elim0 hEA hEB
    (fun i ↦ i.elim0) hunion (fun i ↦ i.elim0) (by omega) (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) (Or.inr (by dsimp [m]; omega)) (Or.inr (by dsimp [m]; omega))

/-- Every double star `SimpleGraph.doubleStar a b` with `1 ≤ a ≤ b` is antimagic. -/
theorem isAntimagic_doubleStar {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (SimpleGraph.doubleStar a b).IsAntimagic :=
  (unionThreePathsZeroIso (SimpleGraph.doubleStar a b)).isAntimagic_iff.mp
    (isAntimagic_doubleStar_unionThreePaths_zero ha hab)

private lemma isAntimagic_of_odd_prefix_partition {a b c : ℕ} {EA EB : Finset ℕ}
    (hc : 1 ≤ c) (h3c : 3 * c ≤ a + b + 1 + 2 * c)
    (hEA : EA.card = a) (hEB : EB.card = b)
    (hunion : insert (a + b + 1 + 2 * c)
      (EA ∪ EB ∪ Finset.univ.biUnion
        (fun i : Fin c ↦ {2 * i.val + 1, a + b + 1 + 2 * c - 1 - i.val})) =
      Finset.Icc 1 (a + b + 1 + 2 * c))
    (hEA_ge : c ≤ ∑ x ∈ EA, x) (hsum_lt : ∑ x ∈ EA, x < ∑ x ∈ EB, x) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  let k := a + b + 1 + 2 * c
  change 3 * c ≤ k at h3c
  let Ep : Fin c → Finset ℕ := fun i ↦ {2 * i.val + 1, k - 1 - i.val}
  have hEp : ∀ i : Fin c, (Ep i).card = 2 := fun i ↦ by
    have := i.isLt
    exact Finset.card_pair (by omega)
  have hEp_sum : ∀ i : Fin c, ∑ x ∈ Ep i, x = k + i.val := fun i ↦ by
    have := i.isLt
    dsimp [Ep]
    rw [Finset.sum_pair (by omega)]
    omega
  refine isAntimagic_of_partition_weights k EA EB Ep hEA hEB hEp hunion
    (fun i j hij ↦ by
      dsimp only at hij; rw [hEp_sum i, hEp_sum j] at hij; exact Fin.ext (by omega))
    (by omega)
    (fun i ↦ by rw [hEp_sum i]; have := i.isLt; exact ⟨by omega, by omega⟩)
    (fun i ↦ by
      rw [hEp_sum i]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))
    (Or.inr (by omega)) (Or.inr (by omega))

private lemma isAntimagic_of_even_residual_set {a b c : ℕ} {U : Finset ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hc4 : c ≤ 4)
    (h3c : 3 * c ≤ a + b + 1 + 2 * c)
    (hU_card : U.card = a + b)
    (h246_sub : ({2, 4, 6} : Finset ℕ) ⊆ U)
    (hU_gt : ∀ y ∈ U \ ({2, 4} : Finset ℕ), 6 ≤ y)
    (hU_union : insert (a + b + 1 + 2 * c)
      (U ∪ Finset.univ.biUnion
        (fun i : Fin c ↦ {2 * i.val + 1, a + b + 1 + 2 * c - 1 - i.val})) =
      Finset.Icc 1 (a + b + 1 + 2 * c)) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  by_cases ha1 : a = 1
  · subst ha1
    let EA : Finset ℕ := {4}
    let EB := U.erase 4
    have h4_mem : 4 ∈ U := h246_sub (by simp)
    have hEA_EB_union : EA ∪ EB = U := by
      ext x; simp only [EA, EB, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      by_cases hx : x = 4 <;> simp [hx, h4_mem]
    have hEA_card : EA.card = 1 := Finset.card_singleton 4
    have hEB_card : EB.card = b := by
      rw [Finset.card_erase_of_mem h4_mem, hU_card]; omega
    have h26_sub : ({2, 6} : Finset ℕ) ⊆ EB := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx6
      · exact Finset.mem_erase.mpr ⟨by omega, h246_sub (by simp)⟩
      · rw [Finset.mem_singleton.mp hx6]
        exact Finset.mem_erase.mpr ⟨by omega, h246_sub (by simp)⟩
    have hEB_ge : 8 ≤ ∑ x ∈ EB, x := by
      have hsub := Finset.sum_le_sum_of_subset (f := id) h26_sub
      rw [Finset.sum_pair (by omega)] at hsub
      exact hsub
    have hEA_eq : ∑ x ∈ EA, x = 4 := Finset.sum_singleton id 4
    exact isAntimagic_of_odd_prefix_partition hc h3c hEA_card hEB_card
      (by rwa [hEA_EB_union]) (by omega) (by omega)
  · have ha2 : 2 ≤ a := by omega
    let EA := minSubset U a
    let EB := U \ EA
    have ha_le : a ≤ U.card := by omega
    have hEA_sub : EA ⊆ U := minSubset_subset U a
    have hEA_EB_union : EA ∪ EB = U := Finset.union_sdiff_of_subset hEA_sub
    have hEA_card : EA.card = a := card_minSubset ha_le
    have hEB_card : EB.card = b := by
      rw [Finset.card_sdiff_of_subset hEA_sub, hU_card, hEA_card]; omega
    have hmin2 : ({2, 4} : Finset ℕ) = minSubset U 2 := by
      refine eq_minSubset_of_forall_lt ?_ (Finset.card_pair (by omega)) fun x hx y hy ↦ ?_
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx4
        · exact h246_sub (by simp)
        · rw [Finset.mem_singleton.mp hx4]; exact h246_sub (by simp)
      · have hy6 : 6 ≤ y := hU_gt y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        omega
    have hEA_ge : 6 ≤ ∑ x ∈ EA, x := by
      have hsub : ({2, 4} : Finset ℕ) ⊆ EA := hmin2.trans_subset (minSubset_mono ha2)
      have hle := Finset.sum_le_sum_of_subset (f := id) hsub
      rw [Finset.sum_pair (by omega)] at hle
      exact hle
    have hsum_lt : ∑ x ∈ EA, x < ∑ x ∈ EB, x :=
      sum_lt_sum_of_forall_lt (Finset.card_pos.mp (by omega)) (by omega)
        fun _ hx _ hy ↦ lt_of_mem_minSubset hx hy
    exact isAntimagic_of_odd_prefix_partition hc h3c hEA_card hEB_card
      (by rwa [hEA_EB_union]) (by omega) hsum_lt

/-- For `1 ≤ a ≤ b`, `unionThreePaths (SimpleGraph.doubleStar a b) 1` is antimagic. -/
theorem isAntimagic_doubleStar_unionThreePaths_one {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (unionThreePaths (SimpleGraph.doubleStar a b) 1).IsAntimagic := by
  let k := a + b + 1 + 2 * 1
  let EA := Finset.Icc 2 (a + 1)
  let EB := Finset.Icc (a + 2) (k - 2)
  have hEA : EA.card = a := by rw [Nat.card_Icc]; omega
  have hEB : EB.card = b := by rw [Nat.card_Icc]; dsimp [k]; omega
  have hunion : insert k
      (EA ∪ EB ∪ Finset.univ.biUnion (fun i : Fin 1 ↦ {2 * i.val + 1, k - 1 - i.val})) =
      Finset.Icc 1 k := by
    ext x
    simp only [EA, EB, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_one, Fin.val_zero,
      Finset.mem_singleton]
    dsimp [k]; omega
  have h2_mem : 2 ∈ EA := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hEA_ge : 2 ≤ ∑ x ∈ EA, x :=
    Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) h2_mem
  have hsum_lt : ∑ x ∈ EA, x < ∑ x ∈ EB, x := by
    refine sum_lt_sum_of_forall_lt ⟨2, h2_mem⟩ (by omega) fun x hx y hy ↦ ?_
    rw [Finset.mem_Icc] at hx hy; omega
  exact isAntimagic_of_odd_prefix_partition le_rfl (by omega) hEA hEB hunion (by omega) hsum_lt

/-- For `1 ≤ a ≤ b`, `unionThreePaths (SimpleGraph.doubleStar a b) 2` is antimagic. -/
theorem isAntimagic_doubleStar_unionThreePaths_two {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (unionThreePaths (SimpleGraph.doubleStar a b) 2).IsAntimagic := by
  let k := a + b + 1 + 2 * 2
  let EA := insert 2 (Finset.Icc 4 (a + 2))
  let EB := Finset.Icc (a + 3) (k - 3)
  have h2_notMem : 2 ∉ Finset.Icc 4 (a + 2) := by simp
  have hEA : EA.card = a := by
    rw [Finset.card_insert_of_notMem h2_notMem, Nat.card_Icc]; omega
  have hEB : EB.card = b := by rw [Nat.card_Icc]; dsimp [k]; omega
  have hunion : insert k
      (EA ∪ EB ∪ Finset.univ.biUnion (fun i : Fin 2 ↦ {2 * i.val + 1, k - 1 - i.val})) =
      Finset.Icc 1 k := by
    ext x
    simp only [EA, EB, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two, Fin.val_zero,
      Fin.val_one, Finset.mem_singleton]
    dsimp [k]; omega
  have h2_mem : 2 ∈ EA := Finset.mem_insert_self 2 _
  have hEA_ge : 2 ≤ ∑ x ∈ EA, x :=
    Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) h2_mem
  have hsum_lt : ∑ x ∈ EA, x < ∑ x ∈ EB, x := by
    refine sum_lt_sum_of_forall_lt ⟨2, h2_mem⟩ (by omega) fun x hx y hy ↦ ?_
    simp only [EA, Finset.mem_insert, Finset.mem_Icc] at hx
    rw [Finset.mem_Icc] at hy; omega
  exact isAntimagic_of_odd_prefix_partition (by omega) (by omega) hEA hEB hunion hEA_ge hsum_lt

/-! ### 3. Intermediate Regimes $3 \le c \le 5$ -/

/-- For `1 ≤ a ≤ b` and `4 ≤ a + b + 1`, `unionThreePaths (SimpleGraph.doubleStar a b) 3` is
antimagic. -/
theorem isAntimagic_doubleStar_unionThreePaths_three {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hm : 4 ≤ a + b + 1) :
    (unionThreePaths (SimpleGraph.doubleStar a b) 3).IsAntimagic := by
  let k := a + b + 1 + 2 * 3
  let Ep : Fin 3 → Finset ℕ := fun i ↦ {2 * i.val + 1, k - 1 - i.val}
  let U := insert 2 (insert 4 (Finset.Icc 6 (k - 4)))
  have hU_card : U.card = a + b := by
    have h4 : 4 ∉ Finset.Icc 6 (k - 4) := by simp
    have h2 : 2 ∉ insert 4 (Finset.Icc 6 (k - 4)) := by simp
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h4, Nat.card_Icc]
    dsimp [k]; omega
  have hU_union : insert k (U ∪ Finset.univ.biUnion Ep) = Finset.Icc 1 k := by
    ext x
    simp only [U, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨hx1, hxk⟩ ↦ ?_⟩
    · rintro (rfl | (rfl | rfl | ⟨hx6, hxk4⟩) | ⟨i, hxi⟩)
      · exact ⟨by dsimp [k]; omega, le_rfl⟩
      · exact ⟨by omega, by dsimp [k]; omega⟩
      · exact ⟨by omega, by dsimp [k]; omega⟩
      · exact ⟨by omega, by omega⟩
      · have := i.isLt
        simp only [Ep, Finset.mem_insert, Finset.mem_singleton] at hxi
        exact ⟨by dsimp [k] at *; omega, by dsimp [k] at *; omega⟩
    · by_cases hxk_eq : x = k
      · exact Or.inl hxk_eq
      · by_cases hx246 : x = 2 ∨ x = 4 ∨ (6 ≤ x ∧ x ≤ k - 4)
        · exact Or.inr (Or.inl hx246)
        · refine Or.inr (Or.inr ?_)
          by_cases hx5 : x ≤ 5
          · have hx135 : x = 1 ∨ x = 3 ∨ x = 5 := by omega
            rcases hx135 with rfl | rfl | rfl
            · exact ⟨0, by simp [Ep]⟩
            · exact ⟨1, by simp [Ep]⟩
            · exact ⟨2, by simp [Ep]⟩
          · refine ⟨⟨k - 1 - x, by dsimp [k] at *; omega⟩, ?_⟩
            simp only [Ep, Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (by dsimp [k] at *; omega)
  refine isAntimagic_of_even_residual_set ha hab (by omega) (by omega) (by omega) hU_card ?_ ?_
    hU_union
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [U, Finset.mem_insert, Finset.mem_Icc]
    dsimp [k]; omega
  · intro y hy
    simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hy
    omega

/-- For `1 ≤ a ≤ b` and `4 ≤ a + b + 1`, `unionThreePaths (SimpleGraph.doubleStar a b) 4` is
antimagic. -/
theorem isAntimagic_doubleStar_unionThreePaths_four {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hm : 4 ≤ a + b + 1) :
    (unionThreePaths (SimpleGraph.doubleStar a b) 4).IsAntimagic := by
  let k := a + b + 1 + 2 * 4
  let Ep : Fin 4 → Finset ℕ := fun i ↦ {2 * i.val + 1, k - 1 - i.val}
  let U := insert 2 (insert 4 (insert 6 (Finset.Icc 8 (k - 5))))
  have hU_card : U.card = a + b := by
    have h6 : 6 ∉ Finset.Icc 8 (k - 5) := by simp
    have h4 : 4 ∉ insert 6 (Finset.Icc 8 (k - 5)) := by simp
    have h2 : 2 ∉ insert 4 (insert 6 (Finset.Icc 8 (k - 5))) := by simp
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h4,
      Finset.card_insert_of_notMem h6, Nat.card_Icc]
    dsimp [k]; omega
  have hU_union : insert k (U ∪ Finset.univ.biUnion Ep) = Finset.Icc 1 k := by
    ext x
    simp only [U, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨hx1, hxk⟩ ↦ ?_⟩
    · rintro (rfl | (rfl | rfl | rfl | ⟨hx8, hxk5⟩) | ⟨i, hxi⟩)
      · exact ⟨by dsimp [k]; omega, le_rfl⟩
      · exact ⟨by omega, by dsimp [k]; omega⟩
      · exact ⟨by omega, by dsimp [k]; omega⟩
      · exact ⟨by omega, by dsimp [k]; omega⟩
      · exact ⟨by omega, by omega⟩
      · have := i.isLt
        simp only [Ep, Finset.mem_insert, Finset.mem_singleton] at hxi
        exact ⟨by dsimp [k] at *; omega, by dsimp [k] at *; omega⟩
    · by_cases hxk_eq : x = k
      · exact Or.inl hxk_eq
      · by_cases hx2468 : x = 2 ∨ x = 4 ∨ x = 6 ∨ (8 ≤ x ∧ x ≤ k - 5)
        · exact Or.inr (Or.inl hx2468)
        · refine Or.inr (Or.inr ?_)
          by_cases hx7 : x ≤ 7
          · have hx1357 : x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 := by omega
            rcases hx1357 with rfl | rfl | rfl | rfl
            · exact ⟨0, by simp [Ep]⟩
            · exact ⟨1, by simp [Ep]⟩
            · exact ⟨2, by simp [Ep]⟩
            · exact ⟨3, by simp [Ep]⟩
          · refine ⟨⟨k - 1 - x, by dsimp [k] at *; omega⟩, ?_⟩
            simp only [Ep, Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (by dsimp [k] at *; omega)
  refine isAntimagic_of_even_residual_set ha hab (by omega) le_rfl (by omega) hU_card ?_ ?_
    hU_union
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [U, Finset.mem_insert, Finset.mem_Icc]
    omega
  · intro y hy
    simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hy
    omega

/-- For `1 ≤ a ≤ b` and `4 ≤ a + b + 1`, `unionThreePaths (SimpleGraph.doubleStar a b) 5` is
antimagic. -/
theorem isAntimagic_doubleStar_unionThreePaths_five {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hm : 4 ≤ a + b + 1) :
    (unionThreePaths (SimpleGraph.doubleStar a b) 5).IsAntimagic := by
  let k := a + b + 1 + 2 * 5
  let Ep : Fin 5 → Finset ℕ := fun i ↦
    if i.val = 0 then {1, 2}
    else if i.val = 1 then {4, k - 3}
    else if i.val = 2 then {7, k - 4}
    else if i.val = 3 then {6, k - 2}
    else {5, k}
  let U := insert (k - 1) (Finset.Icc 8 (k - 5))
  have hEp : ∀ i : Fin 5, (Ep i).card = 2 := by
    intro i; dsimp [Ep]; split_ifs <;> exact Finset.card_pair (by dsimp [k]; omega)
  have hEp_sum : ∀ i : Fin 5,
      ∑ x ∈ Ep i, x =
        if i.val = 0 then 3
        else if i.val = 1 then k + 1
        else if i.val = 2 then k + 3
        else if i.val = 3 then k + 4
        else k + 5 := by
    intro i
    dsimp [Ep]
    split_ifs <;> rw [Finset.sum_pair (by dsimp [k]; omega)]
    all_goals dsimp [k]; omega
  have hEp_inj : Function.Injective (fun i : Fin 5 ↦ ∑ x ∈ Ep i, x) := by
    intro i j hij
    dsimp only at hij
    rw [hEp_sum i, hEp_sum j] at hij
    have := i.isLt; have := j.isLt
    split_ifs at hij <;> exact Fin.ext (by dsimp [k] at *; omega)
  have hEp_bound : ∀ i : Fin 5, ∑ x ∈ Ep i, x = 3 ∨ k < ∑ x ∈ Ep i, x := by
    intro i
    rw [hEp_sum i]
    split_ifs
    · exact Or.inl rfl
    all_goals exact Or.inr (by omega)
  have hk1_notMem : k - 1 ∉ Finset.Icc 8 (k - 5) := by rw [Finset.mem_Icc]; dsimp [k]; omega
  have hU_card : U.card = a + b := by
    rw [Finset.card_insert_of_notMem hk1_notMem, Nat.card_Icc]
    dsimp [k]; omega
  have hU_union : insert 3 (U ∪ Finset.univ.biUnion Ep) = Finset.Icc 1 k := by
    ext x
    simp only [U, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨hx1, hxk⟩ ↦ ?_⟩
    · rintro (rfl | (rfl | ⟨hx8, hxk5⟩) | ⟨i, hxi⟩)
      · exact ⟨by omega, by dsimp [k]; omega⟩
      · exact ⟨by dsimp [k]; omega, by dsimp [k]; omega⟩
      · exact ⟨by omega, by dsimp [k] at *; omega⟩
      · dsimp [Ep] at hxi
        split_ifs at hxi <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hxi <;>
          exact ⟨by dsimp [k] at *; omega, by dsimp [k] at *; omega⟩
    · by_cases hx3 : x = 3
      · exact Or.inl hx3
      · by_cases hxU : x = k - 1 ∨ (8 ≤ x ∧ x ≤ k - 5)
        · exact Or.inr (Or.inl hxU)
        · refine Or.inr (Or.inr ?_)
          have hcases : (x = 1 ∨ x = 2) ∨ (x = 4 ∨ x = k - 3) ∨ (x = 7 ∨ x = k - 4) ∨
              (x = 6 ∨ x = k - 2) ∨ (x = 5 ∨ x = k) := by dsimp [k] at *; omega
          rcases hcases with h0 | h1 | h2 | h3 | h4
          · exact ⟨0, by simp [Ep, h0]⟩
          · exact ⟨1, by simp [Ep, h1]⟩
          · exact ⟨2, by simp [Ep, h2]⟩
          · exact ⟨3, by simp [Ep, h3]⟩
          · exact ⟨4, by simp [Ep, h4]⟩
  by_cases ha1 : a = 1
  · subst ha1
    let EA : Finset ℕ := {k - 1}
    let EB := Finset.Icc 8 (k - 5)
    have hEA_EB_union : EA ∪ EB = U := by
      ext x; simp [EA, EB, U]
    have hEA_card : EA.card = 1 := Finset.card_singleton _
    have hEB_card : EB.card = b := by rw [Nat.card_Icc]; dsimp [k]; omega
    have hEA_sum : 3 + ∑ x ∈ EA, x = k + 2 := by
      rw [Finset.sum_singleton]; dsimp [k]; omega
    have hEB_sum_ge : k + 6 ≤ 3 + ∑ x ∈ EB, x := by
      rw [sum_Icc]
      have hk14 : 14 ≤ k := by dsimp [k]; omega
      have h1 : k - 5 + 1 - 8 = k - 12 := by omega
      have h2 : 8 + (k - 5) = k + 3 := by omega
      rw [h1, h2]
      have hmul : 2 * (k + 3) ≤ (k - 12) * (k + 3) := Nat.mul_le_mul_right (k + 3) (by omega)
      omega
    refine isAntimagic_of_partition_weights 3 EA EB Ep hEA_card hEB_card hEp
      (by rwa [hEA_EB_union]) hEp_inj (by omega)
      (fun i ↦ by
        rw [hEp_sum i]
        split_ifs <;> dsimp [k] at * <;> exact ⟨by omega, by omega⟩)
      hEp_bound (Or.inr (by omega)) (Or.inr (by omega))
  · have ha2 : 2 ≤ a := by omega
    let Eeven := (Finset.range (a - 1)).image (fun j ↦ 8 + 2 * j)
    let EA₀ := insert (k - 1) Eeven
    let EB₀ := U \ EA₀
    have hEeven_sub : Eeven ⊆ Finset.Icc 8 (k - 5) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      dsimp [k]; omega
    have hk1_notEeven : k - 1 ∉ Eeven := fun h ↦ hk1_notMem (hEeven_sub h)
    have hEA₀_sub : EA₀ ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hEeven_sub hx')
    have hEA₀_card : EA₀.card = a := by
      rw [Finset.card_insert_of_notMem hk1_notEeven,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
      omega
    have hEB₀_card : EB₀.card = b := by
      rw [Finset.card_sdiff_of_subset hEA₀_sub, hU_card, hEA₀_card]; omega
    have h8_mem : 8 ∈ EA₀ :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
    have h8k1_sub : ({8, k - 1} : Finset ℕ) ⊆ EA₀ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h8_mem
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_insert_self _ _
    have hEA₀_sum_ge : k + 7 ≤ ∑ x ∈ EA₀, x := by
      have hle := Finset.sum_le_sum_of_subset (f := id) h8k1_sub
      rw [Finset.sum_pair (by dsimp [k]; omega)] at hle
      dsimp [k] at hle ⊢; omega
    have h9_notEA₀ : 9 ∉ EA₀ := by
      simp only [EA₀, Eeven, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      rintro (h | ⟨j, _, hj⟩) <;> dsimp [k] at * <;> omega
    have h9_mem : 9 ∈ EB₀ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by
        dsimp [k]; omega⟩), h9_notEA₀⟩
    have hk5_notEA₀ : k - 5 ∉ EA₀ := by
      simp only [EA₀, Eeven, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      rintro (h | ⟨j, hj, hjeq⟩) <;> dsimp [k] at * <;> omega
    have hk5_mem : k - 5 ∈ EB₀ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by
        dsimp [k]; omega, le_rfl⟩), hk5_notEA₀⟩
    have h9k5_sub : ({9, k - 5} : Finset ℕ) ⊆ EB₀ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h9_mem
      · rw [Finset.mem_singleton.mp hx']; exact hk5_mem
    have hEB₀_sum_ge : k + 4 ≤ ∑ x ∈ EB₀, x := by
      have hle := Finset.sum_le_sum_of_subset (f := id) h9k5_sub
      rw [Finset.sum_pair (by dsimp [k]; omega)] at hle
      dsimp [k] at hle ⊢; omega
    by_cases hsum_ne : ∑ x ∈ EA₀, x ≠ ∑ x ∈ EB₀, x
    · refine isAntimagic_of_partition_weights 3 EA₀ EB₀ Ep hEA₀_card hEB₀_card hEp
        (by rwa [Finset.union_sdiff_of_subset hEA₀_sub]) hEp_inj (by omega)
        (fun i ↦ by
          rw [hEp_sum i]
          split_ifs <;> dsimp [k] at * <;> exact ⟨by omega, by omega⟩)
        hEp_bound (Or.inr (by omega)) (Or.inr (by omega))
    · push Not at hsum_ne
      let EA₁ := insert 9 (EA₀.erase 8)
      let EB₁ := insert 8 (EB₀.erase 9)
      have h9_notErase : 9 ∉ EA₀.erase 8 := fun h ↦ h9_notEA₀ (Finset.erase_subset 8 EA₀ h)
      have h8_notEB₀ : 8 ∉ EB₀ := fun h ↦ (Finset.mem_sdiff.mp h).2 h8_mem
      have h8_notErase : 8 ∉ EB₀.erase 9 := fun h ↦ h8_notEB₀ (Finset.erase_subset 9 EB₀ h)
      have hEA₁_card : EA₁.card = a := by
        rw [Finset.card_insert_of_notMem h9_notErase, Finset.card_erase_of_mem h8_mem, hEA₀_card]
        omega
      have hEB₁_card : EB₁.card = b := by
        rw [Finset.card_insert_of_notMem h8_notErase, Finset.card_erase_of_mem h9_mem, hEB₀_card]
        omega
      have hEA₁_EB₁_union : EA₁ ∪ EB₁ = U := by
        rw [← Finset.union_sdiff_of_subset hEA₀_sub]
        ext x
        simp only [EA₁, EB₁, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hx8 : x = 8
        · subst hx8; exact ⟨fun _ ↦ Or.inl h8_mem, fun _ ↦ Or.inr (Or.inl rfl)⟩
        · by_cases hx9 : x = 9
          · subst hx9; exact ⟨fun _ ↦ Or.inr h9_mem, fun _ ↦ Or.inl (Or.inl rfl)⟩
          · simp [hx8, hx9, EB₀, Finset.mem_sdiff]
      have hEA₁_sum : ∑ x ∈ EA₁, x = ∑ x ∈ EA₀, x + 1 := by
        rw [Finset.sum_insert h9_notErase]
        have h := Finset.add_sum_erase EA₀ id h8_mem
        dsimp at h; omega
      have hEB₁_sum : ∑ x ∈ EB₁, x + 1 = ∑ x ∈ EA₀, x := by
        rw [Finset.sum_insert h8_notErase]
        have h := Finset.add_sum_erase EB₀ id h9_mem
        dsimp at h; omega
      refine isAntimagic_of_partition_weights 3 EA₁ EB₁ Ep hEA₁_card hEB₁_card hEp
        (by rwa [hEA₁_EB₁_union]) hEp_inj (by omega)
        (fun i ↦ by
          rw [hEp_sum i]
          split_ifs <;> dsimp [k] at * <;> exact ⟨by omega, by omega⟩)
        hEp_bound (Or.inr (by omega)) (Or.inr (by omega))

/-! ### 4. Pairing Regime $6 \le c \le 2m + 1$ -/

private lemma isAntimagic_of_swap_one_pair {a b c i₀ eI : ℕ} {P₀ EA : Finset ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hc_quad : (c : ℤ) ≤ tauZero (a + b + 1))
    (hc_p : c ≤ pairCount (a + b + 1 + 2 * c))
    (hi₀ : i₀ ∈ Finset.Icc 1 c)
    (heI_mem : eI ∈ Finset.Icc 1 (a + b + 1 + 2 * c))
    (hP₀_sub : P₀ ⊆ Finset.Icc 1 (a + b + 1 + 2 * c))
    (hP₀_card : P₀.card = 2) (hP₀_sum : ∑ x ∈ P₀, x = eI)
    (hEA_sub : EA ⊆ Finset.Icc 1 (a + b + 1 + 2 * c))
    (hEA_card : EA.card = a)
    (hEA_sum : eI + ∑ x ∈ EA, x = a + b + 1 + 2 * c + i₀)
    (heI_EA : eI ∉ EA) (heI_P₀ : eI ∉ P₀)
    (heI_other : eI ∉ ((Finset.Icc 1 c).erase i₀).biUnion (pairFinset (a + b + 1 + 2 * c)))
    (hEA_P₀ : Disjoint EA P₀)
    (hEA_other :
      Disjoint EA (((Finset.Icc 1 c).erase i₀).biUnion (pairFinset (a + b + 1 + 2 * c))))
    (hP₀_other :
      Disjoint P₀ (((Finset.Icc 1 c).erase i₀).biUnion (pairFinset (a + b + 1 + 2 * c)))) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  let k := a + b + 1 + 2 * c
  change c ≤ pairCount k at hc_p
  let U_other := ((Finset.Icc 1 c).erase i₀).biUnion (pairFinset k)
  let Ep : Fin c → Finset ℕ := fun i ↦ if i.val + 1 = i₀ then P₀ else pairFinset k (i.val + 1)
  have hi₀_bounds : 1 ≤ i₀ ∧ i₀ ≤ c := Finset.mem_Icc.mp hi₀
  have hEp_card : ∀ i : Fin c, (Ep i).card = 2 := fun i ↦ by
    dsimp [Ep]
    split_ifs
    · exact hP₀_card
    · exact card_pairFinset (by omega) (by omega)
  have hEp_union : Finset.univ.biUnion Ep = P₀ ∪ U_other := by
    ext x
    simp only [Ep, U_other, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_erase, Finset.mem_Icc]
    refine ⟨fun ⟨i, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · split_ifs at hx with h
      · exact Or.inl hx
      · exact Or.inr ⟨i.val + 1, ⟨h, by omega, by omega⟩, hx⟩
    · rcases hx with hxP | ⟨j, ⟨hne, hj1, hjc⟩, hxj⟩
      · refine ⟨⟨i₀ - 1, by omega⟩, ?_⟩
        dsimp
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i₀ - 1 + 1 = i₀) h]
        exact hxP
      · refine ⟨⟨j - 1, by omega⟩, ?_⟩
        dsimp
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne (by omega))]
        simpa [show j - 1 + 1 = j by omega] using hxj
  have hU_other_sub : U_other ⊆ Finset.Icc 1 k := fun x hx ↦ by
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨j, hj, hxj⟩
    exact usedPairsUnion_subset_Icc hc_p
      (mem_usedPairsUnion.mpr ⟨j, Finset.erase_subset _ _ hj, hxj⟩)
  have hU_other_card : U_other.card = 2 * (c - 1) := by
    have hpd : (↑((Finset.Icc 1 c).erase i₀) : Set ℕ).PairwiseDisjoint (pairFinset k) := by
      refine (pairwiseDisjoint_pairFinset k).subset fun j hj ↦ ?_
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hj
      exact ⟨hj.2.1, hj.2.2.trans hc_p⟩
    rw [Finset.card_biUnion hpd]
    have hcongr : ∑ j ∈ (Finset.Icc 1 c).erase i₀, (pairFinset k j).card =
        ∑ _j ∈ (Finset.Icc 1 c).erase i₀, 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      exact card_pairFinset hj.2.1 (hj.2.2.trans hc_p)
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hi₀, Nat.card_Icc, Nat.nsmul_eq_mul]
    omega
  let S_used := insert eI (EA ∪ (P₀ ∪ U_other))
  have hS_sub : S_used ⊆ Finset.Icc 1 k := by
    intro x hx
    simp only [S_used, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hxA | hxP | hxO
    · exact heI_mem
    · exact hEA_sub hxA
    · exact hP₀_sub hxP
    · exact hU_other_sub hxO
  have hS_card : S_used.card = 1 + a + 2 * c := by
    have heI_not : eI ∉ EA ∪ (P₀ ∪ U_other) := by
      simp only [Finset.mem_union]
      rintro (h | h | h)
      · exact heI_EA h
      · exact heI_P₀ h
      · exact heI_other h
    rw [Finset.card_insert_of_notMem heI_not,
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hEA_P₀, hEA_other⟩),
      Finset.card_union_of_disjoint hP₀_other, hEA_card, hP₀_card, hU_other_card]
    omega
  let EB := Finset.Icc 1 k \ S_used
  have hEB_card : EB.card = b := by
    rw [Finset.card_sdiff_of_subset hS_sub, Nat.card_Icc, hS_card]
    dsimp [k]; omega
  have hunion : insert eI (EA ∪ EB ∪ Finset.univ.biUnion Ep) = Finset.Icc 1 k := by
    have heq : insert eI (EA ∪ EB ∪ Finset.univ.biUnion Ep) = S_used ∪ EB := by
      rw [hEp_union]
      ext x
      simp only [S_used, Finset.mem_insert, Finset.mem_union]
      tauto
    rw [heq]
    exact Finset.union_sdiff_of_subset hS_sub
  have hw_finset :
      insert (eI + ∑ x ∈ EA, x) (Finset.univ.image fun i : Fin c ↦ ∑ x ∈ Ep i, x) =
        insert eI (Finset.Icc (a + b + 1 + 2 * c + 1) (a + b + 1 + 3 * c)) := by
    rw [hEA_sum]
    ext y
    simp only [Ep, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inr ⟨by omega, by omega⟩
      · split_ifs with h
        · rw [hP₀_sum]; exact Or.inl rfl
        · rw [sum_pairFinset (by omega) (by omega)]
          exact Or.inr ⟨by dsimp [k]; omega, by dsimp [k]; omega⟩
    · rintro (rfl | ⟨hy1, hy2⟩)
      · refine Or.inr ⟨⟨i₀ - 1, by omega⟩, ?_⟩
        dsimp
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i₀ - 1 + 1 = i₀) h]
        exact hP₀_sum
      · by_cases hj : y - k = i₀
        · exact Or.inl (by dsimp [k] at hj ⊢; omega)
        · refine Or.inr ⟨⟨y - k - 1, by dsimp [k] at *; omega⟩, ?_⟩
          dsimp
          have hne : y - k - 1 + 1 ≠ i₀ := by dsimp [k] at *; omega
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
            sum_pairFinset (by dsimp [k] at *; omega) (by dsimp [k] at *; omega)]
          dsimp [k] at *; omega
  exact isAntimagic_of_prop5_partition ha hb hc hc_quad eI EA EB Ep hEA_card hEB_card hEp_card
    hunion hw_finset

private lemma usedPairsUnion_succ {k n : ℕ} :
    usedPairsUnion k (n + 1) = usedPairsUnion k n ∪ pairFinset k (n + 1) := by
  ext x
  simp only [usedPairsUnion_def, Finset.mem_biUnion, Finset.mem_union, Finset.mem_Icc]
  refine ⟨fun ⟨j, ⟨hj1, hj2⟩, hxj⟩ ↦ ?_, ?_⟩
  · by_cases hjn : j = n + 1
    · subst hjn; exact Or.inr hxj
    · exact Or.inl ⟨j, ⟨hj1, by omega⟩, hxj⟩
  · rintro (⟨j, ⟨hj1, hj2⟩, hxj⟩ | hxn)
    · exact ⟨j, ⟨hj1, by omega⟩, hxj⟩
    · exact ⟨n + 1, ⟨by omega, le_rfl⟩, hxn⟩

private lemma isAntimagic_of_three_internal_partition {a b c : ℕ} {EA EB : Finset ℕ}
    (hc : 1 ≤ c) (hk17 : 17 ≤ a + b + 1 + 2 * c)
    (hc_sub_p : c - 1 ≤ pairCount (a + b + 1 + 2 * c))
    (hEA_card : EA.card = a) (hEB_card : EB.card = b)
    (hAB_union : EA ∪ EB =
      Finset.Icc 4 (a + b + 1 + 2 * c) \ usedPairsUnion (a + b + 1 + 2 * c) (c - 1))
    (hwA_ge : a + b + 1 + 3 * c ≤ 3 + ∑ x ∈ EA, x)
    (hsum_lt : ∑ x ∈ EA, x < ∑ x ∈ EB, x) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  let k := a + b + 1 + 2 * c
  change c - 1 ≤ pairCount k at hc_sub_p
  let Ep : Fin c → Finset ℕ := fun i ↦
    if i.val + 1 < c then pairFinset k (i.val + 1) else {1, 2}
  have hEp_card : ∀ i : Fin c, (Ep i).card = 2 := fun i ↦ by
    dsimp [Ep]
    split_ifs with h
    · exact card_pairFinset (by omega) (by omega)
    · exact Finset.card_pair (by omega)
  have hEp_sum : ∀ i : Fin c,
      ∑ x ∈ Ep i, x = if i.val + 1 < c then k + (i.val + 1) else 3 := fun i ↦ by
    dsimp [Ep]
    split_ifs with h
    · exact sum_pairFinset (by omega) (by omega)
    · rfl
  have hEp_inj : Function.Injective (fun i : Fin c ↦ ∑ x ∈ Ep i, x) := by
    intro i j hij
    dsimp only at hij
    rw [hEp_sum i, hEp_sum j] at hij
    split_ifs at hij <;> apply Fin.ext <;> dsimp [k] at * <;> omega
  have hEp_union : Finset.univ.biUnion Ep = ({1, 2} : Finset ℕ) ∪ usedPairsUnion k (c - 1) := by
    ext x
    simp only [Ep, usedPairsUnion_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_Icc]
    refine ⟨fun ⟨i, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · split_ifs at hx with h
      · exact Or.inr ⟨i.val + 1, ⟨by omega, by omega⟩, hx⟩
      · exact Or.inl hx
    · rcases hx with hx12 | ⟨j, ⟨hj1, hjc⟩, hxj⟩
      · refine ⟨⟨c - 1, by omega⟩, ?_⟩
        dsimp
        rw [ite_eq_right_iff.mpr (by omega)]
        exact hx12
      · refine ⟨⟨j - 1, by omega⟩, ?_⟩
        dsimp
        rw [ite_eq_left_iff.mpr (by omega)]
        simpa [show j - 1 + 1 = j by omega] using hxj
  have hused_sub : usedPairsUnion k (c - 1) ⊆ Finset.Icc 4 k :=
    usedPairsUnion_subset_Icc_four hk17 hc_sub_p
  have hunion : insert 3 (EA ∪ EB ∪ Finset.univ.biUnion Ep) = Finset.Icc 1 k := by
    rw [hAB_union, hEp_union]
    have h4k : Finset.Icc 4 k \ usedPairsUnion k (c - 1) ∪
        (({1, 2} : Finset ℕ) ∪ usedPairsUnion k (c - 1)) =
        ({1, 2} : Finset ℕ) ∪ Finset.Icc 4 k := by
      have hsdiff := Finset.sdiff_union_of_subset hused_sub
      ext x
      simp only [Finset.mem_union] at hsdiff ⊢
      have hx := Finset.ext_iff.mp hsdiff x
      simp only [Finset.mem_union] at hx
      tauto
    rw [h4k]
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    dsimp [k] at hk17 ⊢
    omega
  refine isAntimagic_of_partition_weights 3 EA EB Ep hEA_card hEB_card hEp_card hunion hEp_inj
    (by omega)
    (fun i ↦ by
      rw [hEp_sum i]
      split_ifs <;> dsimp [k] at * <;> exact ⟨by omega, by omega⟩)
    (fun i ↦ by
      rw [hEp_sum i]
      split_ifs
      · exact Or.inr (by dsimp [k] at *; omega)
      · exact Or.inl rfl)
    (Or.inr (by omega)) (Or.inr (by omega))

/-- For `1 ≤ a ≤ b`, `6 ≤ c ≤ 2 * (a + b + 1) + 1`, and `(c : ℤ) ≤ tauZero (a + b + 1)`,
`unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic. -/
theorem isAntimagic_doubleStar_unionThreePaths_of_six_le_le_two_mul_add_one {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : 6 ≤ c) (hc_lin : c ≤ 2 * (a + b + 1) + 1)
    (hc_quad : (c : ℤ) ≤ tauZero (a + b + 1)) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  let m := a + b + 1
  let k := a + b + 1 + 2 * c
  have hm5 : 5 ≤ m := five_le_of_six_le_le_tauZero hc hc_quad
  have hk17 : 17 ≤ k := by dsimp [k, m] at *; omega
  have hc_p : c ≤ pairCount k := c_le_pairCount_of_le_two_mul_add_one hc_lin
  have hb1 : 1 ≤ b := ha.trans hab
  have hc1 : 1 ≤ c := by omega
  by_cases ha1 : a = 1
  · subst ha1
    let Sα := (Finset.Icc 1 c).image (alphaLabel k)
    have hSα_ne : Sα.Nonempty :=
      ⟨alphaLabel k 1, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hc1⟩)⟩
    let α₀ := Sα.min' hSα_ne
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_image.mp (Sα.min'_mem hSα_ne)
    change alphaLabel k i₀ = α₀ at hi₀_eq
    have hi₀_bounds : 1 ≤ i₀ ∧ i₀ ≤ c := Finset.mem_Icc.mp hi₀
    have hα₀_ge4 : 4 ≤ α₀ :=
      hi₀_eq ▸ four_le_alphaLabel hk17 hi₀_bounds.1 (hi₀_bounds.2.trans hc_p)
    have hα₀_Icc : α₀ ∈ Finset.Icc 1 k :=
      hi₀_eq ▸ alphaLabel_mem_Icc hi₀_bounds.1 (hi₀_bounds.2.trans hc_p)
    have hused_ge_α₀ : ∀ x ∈ usedPairsUnion k c, α₀ ≤ x := by
      intro x hx
      rcases mem_usedPairsUnion.mp hx with ⟨j, hj, hxj⟩
      have hj_bounds := Finset.mem_Icc.mp hj
      have hmin_j : α₀ ≤ alphaLabel k j := Sα.min'_le _ (Finset.mem_image_of_mem _ hj)
      rw [pairFinset_def, Finset.mem_insert, Finset.mem_singleton] at hxj
      rcases hxj with rfl | rfl
      · exact hmin_j
      · exact hmin_j.trans (alphaLabel_lt_betaLabel hj_bounds.1 (hj_bounds.2.trans hc_p)).le
    let P₀ : Finset ℕ := {1, α₀ - 1}
    let EA : Finset ℕ := {betaLabel k i₀}
    have hP₀_lt_α₀ : ∀ x ∈ P₀, x < α₀ := by
      intro x hx
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    have hP₀_sub : P₀ ⊆ Finset.Icc 1 k := by
      intro x hx
      have hαk := (Finset.mem_Icc.mp hα₀_Icc).2
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
      omega
    have hEA_sub : EA ⊆ Finset.Icc 1 k := by
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact betaLabel_mem_Icc hi₀_bounds.1 (hi₀_bounds.2.trans hc_p)
    have hαβ_lt : α₀ < betaLabel k i₀ :=
      hi₀_eq ▸ alphaLabel_lt_betaLabel hi₀_bounds.1 (hi₀_bounds.2.trans hc_p)
    have hother_disj_i₀ :
        Disjoint (pairFinset k i₀) (((Finset.Icc 1 c).erase i₀).biUnion (pairFinset k)) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      exact pairwiseDisjoint_pairFinset k
        ⟨hi₀_bounds.1, hi₀_bounds.2.trans hc_p⟩ ⟨hj.2.1, hj.2.2.trans hc_p⟩ hj.1.symm
    refine isAntimagic_of_swap_one_pair le_rfl hb1 hc1 hc_quad hc_p hi₀ hα₀_Icc hP₀_sub
      (Finset.card_pair (by omega))
      (by rw [Finset.sum_pair (by omega)]; omega)
      hEA_sub (Finset.card_singleton _)
      (by
        rw [Finset.sum_singleton, ← hi₀_eq]
        exact alphaLabel_add_betaLabel hi₀_bounds.1 (hi₀_bounds.2.trans hc_p))
      (by simp [EA, hαβ_lt.ne])
      (fun h ↦ (lt_irrefl α₀) (hP₀_lt_α₀ α₀ h))
      (fun h ↦ Finset.disjoint_left.mp hother_disj_i₀
        (by rw [pairFinset_def, hi₀_eq]; exact Finset.mem_insert_self _ _) h)
      (Finset.disjoint_left.mpr fun x hxA hxP ↦ by
        rw [Finset.mem_singleton.mp hxA] at hxP
        exact absurd (hP₀_lt_α₀ _ hxP) (by omega))
      (Finset.disjoint_left.mpr fun x hxA hxO ↦
        Finset.disjoint_left.mp hother_disj_i₀
          (by rw [Finset.mem_singleton.mp hxA, pairFinset_def]; simp) hxO)
      (Finset.disjoint_left.mpr fun x hxP hxO ↦ by
        rw [Finset.mem_biUnion] at hxO
        rcases hxO with ⟨j, hj, hxj⟩
        have hx_used : x ∈ usedPairsUnion k c :=
          mem_usedPairsUnion.mpr ⟨j, Finset.erase_subset _ _ hj, hxj⟩
        exact absurd (hP₀_lt_α₀ x hxP) (not_lt.mpr (hused_ge_α₀ x hx_used)))
  · have ha2 : 2 ≤ a := by omega
    by_cases hcp1 : c + 1 ≤ pairCount k
    · let X := Finset.Icc 4 k \ usedPairsUnion k (c + 1)
      have hused_sub : usedPairsUnion k (c + 1) ⊆ Finset.Icc 4 k :=
        usedPairsUnion_subset_Icc_four hk17 hcp1
      have hX_card : X.card = a + b - 4 := by
        rw [Finset.card_sdiff_of_subset hused_sub, Nat.card_Icc, card_usedPairsUnion hcp1]
        dsimp [k]; omega
      let M := minSubset X (a - 2)
      let R := X \ M
      have hM_sub : M ⊆ X := minSubset_subset X (a - 2)
      have hM_card : M.card = a - 2 := card_minSubset (by omega)
      have hR_card : R.card = b - 2 := by
        rw [Finset.card_sdiff_of_subset hM_sub, hX_card, hM_card]; omega
      let EA := pairFinset k c ∪ M
      let EB := pairFinset k (c + 1) ∪ R
      have hpc_sub : pairFinset k c ⊆ usedPairsUnion k (c + 1) := fun x hx ↦
        mem_usedPairsUnion.mpr ⟨c, Finset.mem_Icc.mpr ⟨hc1, by omega⟩, hx⟩
      have hpc1_sub : pairFinset k (c + 1) ⊆ usedPairsUnion k (c + 1) := fun x hx ↦
        mem_usedPairsUnion.mpr ⟨c + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hx⟩
      have hdisj_EA : Disjoint (pairFinset k c) M :=
        Finset.disjoint_left.mpr fun x hxP hxM ↦
          (Finset.mem_sdiff.mp (hM_sub hxM)).2 (hpc_sub hxP)
      have hdisj_EB : Disjoint (pairFinset k (c + 1)) R :=
        Finset.disjoint_left.mpr fun x hxP hxR ↦
          (Finset.mem_sdiff.mp (Finset.sdiff_subset hxR)).2 (hpc1_sub hxP)
      have hEA_card : EA.card = a := by
        rw [Finset.card_union_of_disjoint hdisj_EA, card_pairFinset hc1 hc_p, hM_card]; omega
      have hEB_card : EB.card = b := by
        rw [Finset.card_union_of_disjoint hdisj_EB, card_pairFinset (by omega) hcp1, hR_card]
        omega
      have hEA_sum : ∑ x ∈ EA, x = k + c + ∑ x ∈ M, x := by
        rw [Finset.sum_union hdisj_EA, sum_pairFinset hc1 hc_p]
      have hEB_sum : ∑ x ∈ EB, x = k + (c + 1) + ∑ x ∈ R, x := by
        rw [Finset.sum_union hdisj_EB, sum_pairFinset (by omega) hcp1]
      have hMR_le : ∑ x ∈ M, x ≤ ∑ x ∈ R, x :=
        sum_le_sum_of_forall_lt (by omega) fun _ hx _ hy ↦ lt_of_mem_minSubset hx hy
      have hAB_union : EA ∪ EB = Finset.Icc 4 k \ usedPairsUnion k (c - 1) := by
        have hMR_union : M ∪ R = X := Finset.union_sdiff_of_subset hM_sub
        have hu1 : usedPairsUnion k (c + 1) =
            usedPairsUnion k (c - 1) ∪ pairFinset k c ∪ pairFinset k (c + 1) := by
          conv_lhs => rw [usedPairsUnion_succ]
          have hc_eq : c = c - 1 + 1 := by omega
          conv_lhs => arg 1; rw [hc_eq, usedPairsUnion_succ, ← hc_eq]
        have hpc_Icc4 : pairFinset k c ⊆ Finset.Icc 4 k := hpc_sub.trans hused_sub
        have hpc1_Icc4 : pairFinset k (c + 1) ⊆ Finset.Icc 4 k := hpc1_sub.trans hused_sub
        have hdisj_c_cm1 : Disjoint (pairFinset k c) (usedPairsUnion k (c - 1)) := by
          rw [usedPairsUnion_def, Finset.disjoint_biUnion_right]
          intro j hj
          rw [Finset.mem_Icc] at hj
          exact pairwiseDisjoint_pairFinset k ⟨hc1, hc_p⟩ ⟨hj.1, by omega⟩ (by omega)
        have hdisj_c1_cm1 : Disjoint (pairFinset k (c + 1)) (usedPairsUnion k (c - 1)) := by
          rw [usedPairsUnion_def, Finset.disjoint_biUnion_right]
          intro j hj
          rw [Finset.mem_Icc] at hj
          exact pairwiseDisjoint_pairFinset k ⟨by omega, hcp1⟩ ⟨hj.1, by omega⟩ (by omega)
        ext x
        simp only [EA, EB, Finset.mem_union, Finset.mem_sdiff]
        have hxMR : x ∈ M ∨ x ∈ R ↔ x ∈ Finset.Icc 4 k ∧ x ∉ usedPairsUnion k (c + 1) := by
          rw [← Finset.mem_union, hMR_union, Finset.mem_sdiff]
        rw [hu1] at hxMR
        simp only [Finset.mem_union] at hxMR
        constructor
        · rintro ((hxc | hxM) | (hxc1 | hxR))
          · exact ⟨hpc_Icc4 hxc, Finset.disjoint_left.mp hdisj_c_cm1 hxc⟩
          · exact ⟨(hxMR.mp (Or.inl hxM)).1, fun h ↦ (hxMR.mp (Or.inl hxM)).2 (Or.inl (Or.inl h))⟩
          · exact ⟨hpc1_Icc4 hxc1, Finset.disjoint_left.mp hdisj_c1_cm1 hxc1⟩
          · exact ⟨(hxMR.mp (Or.inr hxR)).1, fun h ↦ (hxMR.mp (Or.inr hxR)).2 (Or.inl (Or.inl h))⟩
        · rintro ⟨hx4k, hxnot⟩
          by_cases hxc : x ∈ pairFinset k c
          · exact Or.inl (Or.inl hxc)
          · by_cases hxc1 : x ∈ pairFinset k (c + 1)
            · exact Or.inr (Or.inl hxc1)
            · rcases hxMR.mpr ⟨hx4k, by tauto⟩ with hxM | hxR
              · exact Or.inl (Or.inr hxM)
              · exact Or.inr (Or.inr hxR)
      exact isAntimagic_of_three_internal_partition hc1 hk17 (by dsimp [k] at hc_p; omega)
        hEA_card hEB_card hAB_union (by rw [hEA_sum]; dsimp [k]; omega)
        (by rw [hEA_sum, hEB_sum]; omega)
    · have hpc_eq : pairCount k = c := by omega
      let X := Finset.Icc 4 k \ usedPairsUnion k c
      have hused_sub : usedPairsUnion k c ⊆ Finset.Icc 4 k :=
        usedPairsUnion_subset_Icc_four hk17 hc_p
      have hX_card : X.card = a + b - 2 := by
        rw [Finset.card_sdiff_of_subset hused_sub, Nat.card_Icc, card_usedPairsUnion hc_p]
        dsimp [k]; omega
      have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
      let lam := X.max' hX_ne
      have hlam_mem : lam ∈ X := X.max'_mem hX_ne
      have hlam_max1 : maxSubset X 1 = {lam} := maxSubset_one hX_ne
      let M₂ := minSubset X (a - 2)
      let M₁ := minSubset X (a - 1)
      have hM₁_disj_lam : Disjoint M₁ {lam} :=
        hlam_max1 ▸ disjoint_minSubset_maxSubset (by omega)
      have hlam_not_M₁ : lam ∉ M₁ :=
        fun h ↦ Finset.disjoint_right.mp hM₁_disj_lam (Finset.mem_singleton_self lam) h
      have hM₂_sub_M₁ : M₂ ⊆ M₁ := minSubset_mono (by omega)
      have hlam_not_M₂ : lam ∉ M₂ := fun h ↦ hlam_not_M₁ (hM₂_sub_M₁ h)
      have hX_sub_Icc1 : X ⊆ Finset.Icc 1 k := fun x hx ↦ by
        have hx4 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
        exact Finset.mem_Icc.mpr ⟨by omega, hx4.2⟩
      let s₁ := 3 + lam + ∑ x ∈ M₂, x
      let s₂ := 3 + lam + ∑ x ∈ M₁, x
      by_cases hs₁_le : s₁ ≤ k
      · have hlam_ge4 : 4 ≤ lam := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlam_mem).1).1
        have hs₁_Icc4 : s₁ ∈ Finset.Icc 4 k := Finset.mem_Icc.mpr ⟨by dsimp [s₁]; omega, hs₁_le⟩
        have hs₁_notX : s₁ ∉ X := fun h ↦ by
          have := X.le_max' s₁ h; change s₁ ≤ lam at this; dsimp [s₁] at this; omega
        have hs₁_used : s₁ ∈ usedPairsUnion k c := by
          by_contra hnot
          exact hs₁_notX (Finset.mem_sdiff.mpr ⟨hs₁_Icc4, hnot⟩)
        obtain ⟨i₁, hi₁, hs₁_pair⟩ := mem_usedPairsUnion.mp hs₁_used
        have hi₁_bounds := Finset.mem_Icc.mp hi₁
        let y := k + i₁ - s₁
        have hy_pair : y ∈ pairFinset k i₁ ∧ y ≠ s₁ ∧ s₁ + y = k + i₁ := by
          have hsum := alphaLabel_add_betaLabel hi₁_bounds.1 (hi₁_bounds.2.trans hc_p)
          have hne := alphaLabel_ne_betaLabel hi₁_bounds.1 (hi₁_bounds.2.trans hc_p)
          rw [pairFinset_def, Finset.mem_insert, Finset.mem_singleton] at hs₁_pair ⊢
          rcases hs₁_pair with h1 | h1
          · exact ⟨Or.inr (by dsimp [y]; omega), by dsimp [y]; omega, by dsimp [y]; omega⟩
          · exact ⟨Or.inl (by dsimp [y]; omega), by dsimp [y]; omega, by dsimp [y]; omega⟩
        have hy_used : y ∈ usedPairsUnion k c := mem_usedPairsUnion.mpr ⟨i₁, hi₁, hy_pair.1⟩
        have hy_notX : y ∉ X := fun h ↦ (Finset.mem_sdiff.mp h).2 hy_used
        let EA := insert y (insert lam M₂)
        have hy_not_ins : y ∉ insert lam M₂ := by
          rw [Finset.mem_insert]
          rintro (hy_eq | hyM)
          · exact hy_notX (hy_eq ▸ hlam_mem)
          · exact hy_notX (minSubset_subset X (a - 2) hyM)
        have hEA_card : EA.card = a := by
          rw [Finset.card_insert_of_notMem hy_not_ins, Finset.card_insert_of_notMem hlam_not_M₂,
            card_minSubset (by omega)]
          omega
        have hEA_sum : 3 + ∑ x ∈ EA, x = k + i₁ := by
          rw [Finset.sum_insert hy_not_ins, Finset.sum_insert hlam_not_M₂]
          have hsy := hy_pair.2.2
          dsimp [s₁] at hsy; omega
        have hEA_Icc4 : EA ⊆ Finset.Icc 4 k := by
          intro x hx
          simp only [EA, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hxM
          · exact hused_sub hy_used
          · exact (Finset.mem_sdiff.mp hlam_mem).1
          · exact (Finset.mem_sdiff.mp (minSubset_subset X (a - 2) hxM)).1
        have hEA_Icc1 : EA ⊆ Finset.Icc 1 k := fun x hx ↦ by
          have hx4 := Finset.mem_Icc.mp (hEA_Icc4 hx)
          exact Finset.mem_Icc.mpr ⟨by omega, hx4.2⟩
        have hother_sub_used :
            ((Finset.Icc 1 c).erase i₁).biUnion (pairFinset k) ⊆ usedPairsUnion k c := by
          intro x hx
          rw [Finset.mem_biUnion] at hx
          rcases hx with ⟨j, hj, hxj⟩
          exact mem_usedPairsUnion.mpr ⟨j, Finset.erase_subset _ _ hj, hxj⟩
        have hEA_other : Disjoint EA (((Finset.Icc 1 c).erase i₁).biUnion (pairFinset k)) := by
          rw [Finset.disjoint_left]
          intro x hxA hxO
          simp only [EA, Finset.mem_insert] at hxA
          rcases hxA with rfl | rfl | hxM
          · rw [Finset.mem_biUnion] at hxO
            rcases hxO with ⟨j, hj, hxj⟩
            rw [Finset.mem_erase, Finset.mem_Icc] at hj
            exact Finset.disjoint_left.mp (pairwiseDisjoint_pairFinset k
              ⟨hi₁_bounds.1, hi₁_bounds.2.trans hc_p⟩ ⟨hj.2.1, hj.2.2.trans hc_p⟩ hj.1.symm)
              hy_pair.1 hxj
          · exact (Finset.mem_sdiff.mp hlam_mem).2 (hother_sub_used hxO)
          · exact (Finset.mem_sdiff.mp (minSubset_subset X (a - 2) hxM)).2 (hother_sub_used hxO)
        refine isAntimagic_of_swap_one_pair (P₀ := {1, 2}) ha hb1 hc1 hc_quad hc_p hi₁
          (Finset.mem_Icc.mpr ⟨by omega, by dsimp [k] at hk17; omega⟩)
          (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [k] at hk17; omega⟩)
          (Finset.card_pair (by omega)) (by decide) hEA_Icc1 hEA_card hEA_sum
          (fun h ↦ by have := Finset.mem_Icc.mp (hEA_Icc4 h); omega)
          (by decide)
          (fun h ↦ by have := Finset.mem_Icc.mp (hused_sub (hother_sub_used h)); omega)
          (Finset.disjoint_left.mpr fun x hxA hxP ↦ by
            have := Finset.mem_Icc.mp (hEA_Icc4 hxA)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxP; omega)
          hEA_other
          (Finset.disjoint_left.mpr fun x hxP hxO ↦ by
            have := Finset.mem_Icc.mp (hused_sub (hother_sub_used hxO))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxP; omega)
      · push Not at hs₁_le
        by_cases hs₂_le : s₂ ≤ k + c
        · have hs₁_le_s₂ : s₁ ≤ s₂ := by
            dsimp [s₁, s₂, M₁, M₂]
            have := sum_minSubset_mono (X := X) (show a - 2 ≤ a - 1 by omega)
            omega
          let i₂ := s₂ - k
          have hi₂ : i₂ ∈ Finset.Icc 1 c := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          let EA := insert lam M₁
          have hEA_sub_X : EA ⊆ X := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxM
            · exact hlam_mem
            · exact minSubset_subset X (a - 1) hxM
          have hEA_card : EA.card = a := by
            rw [Finset.card_insert_of_notMem hlam_not_M₁, card_minSubset (by omega)]
            omega
          have hEA_sum : 3 + ∑ x ∈ EA, x = k + i₂ := by
            rw [Finset.sum_insert hlam_not_M₁]
            dsimp [s₂, i₂] at hs₁_le hs₂_le hs₁_le_s₂ ⊢
            omega
          have hEA_Icc4 : EA ⊆ Finset.Icc 4 k :=
            fun x hx ↦ (Finset.mem_sdiff.mp (hEA_sub_X hx)).1
          have hother_sub_used :
              ((Finset.Icc 1 c).erase i₂).biUnion (pairFinset k) ⊆ usedPairsUnion k c := by
            intro x hx
            rw [Finset.mem_biUnion] at hx
            rcases hx with ⟨j, hj, hxj⟩
            exact mem_usedPairsUnion.mpr ⟨j, Finset.erase_subset _ _ hj, hxj⟩
          refine isAntimagic_of_swap_one_pair (P₀ := {1, 2}) ha hb1 hc1 hc_quad hc_p hi₂
            (Finset.mem_Icc.mpr ⟨by omega, by dsimp [k] at hk17; omega⟩)
            (fun x hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [k] at hk17; omega⟩)
            (Finset.card_pair (by omega)) (by decide)
            (hEA_sub_X.trans hX_sub_Icc1) hEA_card hEA_sum
            (fun h ↦ by have := Finset.mem_Icc.mp (hEA_Icc4 h); omega)
            (by decide)
            (fun h ↦ by have := Finset.mem_Icc.mp (hused_sub (hother_sub_used h)); omega)
            (Finset.disjoint_left.mpr fun x hxA hxP ↦ by
              have := Finset.mem_Icc.mp (hEA_Icc4 hxA)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxP; omega)
            (Finset.disjoint_left.mpr fun x hxA hxO ↦
              (Finset.mem_sdiff.mp (hEA_sub_X hxA)).2 (hother_sub_used hxO))
            (Finset.disjoint_left.mpr fun x hxP hxO ↦ by
              have := Finset.mem_Icc.mp (hused_sub (hother_sub_used hxO))
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxP; omega)
        · push Not at hs₂_le
          let EA := insert lam M₁
          have hEA_sub_X : EA ⊆ X := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxM
            · exact hlam_mem
            · exact minSubset_subset X (a - 1) hxM
          have hEA_card : EA.card = a := by
            rw [Finset.card_insert_of_notMem hlam_not_M₁, card_minSubset (by omega)]
            omega
          let R := X \ EA
          have hR_card : R.card = b - 2 := by
            rw [Finset.card_sdiff_of_subset hEA_sub_X, hX_card, hEA_card]; omega
          let EB := R ∪ pairFinset k c
          have hpc_sub : pairFinset k c ⊆ usedPairsUnion k c := fun x hx ↦
            mem_usedPairsUnion.mpr ⟨c, Finset.mem_Icc.mpr ⟨hc1, le_rfl⟩, hx⟩
          have hdisj_R_pc : Disjoint R (pairFinset k c) :=
            Finset.disjoint_left.mpr fun x hxR hxc ↦
              (Finset.mem_sdiff.mp (Finset.sdiff_subset hxR)).2 (hpc_sub hxc)
          have hEB_card : EB.card = b := by
            rw [Finset.card_union_of_disjoint hdisj_R_pc, hR_card, card_pairFinset hc1 hc_p]
            omega
          have h2lam_lt : 2 * lam < k + c := by
            have hp_div : (2 * k + 1) / 5 = c := by rw [← pairCount_def, hpc_eq]
            have hm_lt_c : m + 2 ≤ c := by dsimp [k, m] at hp_div hm5 ⊢; omega
            have hlam_unused : lam ∈ unusedLabels k (pairCount k) := by
              rw [hpc_eq, unusedLabels_def, Finset.mem_sdiff]
              exact ⟨hX_sub_Icc1 hlam_mem, (Finset.mem_sdiff.mp hlam_mem).2⟩
            have hlam_le : lam ≤ k - c :=
              hpc_eq ▸ le_sub_pairCount_of_mem_unusedLabels hlam_unused
            dsimp [k, m] at hm_lt_c hlam_le ⊢
            omega
          have hM₁_sdiff_card : (M₁ \ M₂).card = 1 := by
            rw [Finset.card_sdiff_of_subset hM₂_sub_M₁, card_minSubset (by omega),
              card_minSubset (by omega)]
            omega
          obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hM₁_sdiff_card
          have hx₀_mem : x₀ ∈ M₁ :=
            (Finset.mem_sdiff.mp (hx₀_eq ▸ Finset.mem_singleton_self x₀)).1
          have hx₀_lt_lam : x₀ < lam :=
            lt_of_le_of_ne (X.le_max' x₀ (minSubset_subset X (a - 1) hx₀_mem))
              fun h ↦ hlam_not_M₁ (h ▸ hx₀_mem)
          have hM₁_sum : ∑ x ∈ M₁, x = ∑ x ∈ M₂, x + x₀ := by
            have hsdiff : ∑ x ∈ M₁ \ M₂, x + ∑ x ∈ M₂, x = ∑ x ∈ M₁, x :=
              Finset.sum_sdiff hM₂_sub_M₁
            rw [hx₀_eq, Finset.sum_singleton] at hsdiff
            omega
          have hM₂_le_R : ∑ x ∈ M₂, x ≤ ∑ x ∈ R, x := by
            refine sum_le_sum_of_forall_lt (by rw [card_minSubset (by omega), hR_card]; omega)
              fun x hx y hy ↦ lt_of_mem_minSubset hx ?_
            rw [Finset.mem_sdiff] at hy ⊢
            exact ⟨hy.1, fun hyM₂ ↦ hy.2 (Finset.mem_insert_of_mem (hM₂_sub_M₁ hyM₂))⟩
          have hEA_sum : ∑ x ∈ EA, x = lam + ∑ x ∈ M₁, x := Finset.sum_insert hlam_not_M₁
          have hEB_sum : ∑ x ∈ EB, x = ∑ x ∈ R, x + (k + c) := by
            rw [Finset.sum_union hdisj_R_pc, sum_pairFinset hc1 hc_p]
          have hAB_union : EA ∪ EB = Finset.Icc 4 k \ usedPairsUnion k (c - 1) := by
            have hEAR : EA ∪ R = X := Finset.union_sdiff_of_subset hEA_sub_X
            have hu1 : usedPairsUnion k c = usedPairsUnion k (c - 1) ∪ pairFinset k c := by
              have hc_eq : c = c - 1 + 1 := by omega
              conv_lhs => rw [hc_eq, usedPairsUnion_succ, ← hc_eq]
            have hpc_Icc4 : pairFinset k c ⊆ Finset.Icc 4 k := hpc_sub.trans hused_sub
            have hdisj_c_cm1 : Disjoint (pairFinset k c) (usedPairsUnion k (c - 1)) := by
              rw [usedPairsUnion_def, Finset.disjoint_biUnion_right]
              intro j hj
              rw [Finset.mem_Icc] at hj
              exact pairwiseDisjoint_pairFinset k ⟨hc1, hc_p⟩ ⟨hj.1, by omega⟩ (by omega)
            ext x
            have hxX : x ∈ EA ∨ x ∈ R ↔ x ∈ Finset.Icc 4 k ∧ x ∉ usedPairsUnion k c := by
              rw [← Finset.mem_union, hEAR, Finset.mem_sdiff]
            rw [hu1] at hxX
            simp only [EB, Finset.mem_union, Finset.mem_sdiff] at hxX ⊢
            constructor
            · rintro (hxA | hxR | hxc)
              · exact ⟨(hxX.mp (Or.inl hxA)).1, fun h ↦ (hxX.mp (Or.inl hxA)).2 (Or.inl h)⟩
              · exact ⟨(hxX.mp (Or.inr hxR)).1, fun h ↦ (hxX.mp (Or.inr hxR)).2 (Or.inl h)⟩
              · exact ⟨hpc_Icc4 hxc, Finset.disjoint_left.mp hdisj_c_cm1 hxc⟩
            · rintro ⟨hx4k, hxnot⟩
              by_cases hxc : x ∈ pairFinset k c
              · exact Or.inr (Or.inr hxc)
              · rcases hxX.mpr ⟨hx4k, by tauto⟩ with hxA | hxR
                · exact Or.inl hxA
                · exact Or.inr (Or.inl hxR)
          exact isAntimagic_of_three_internal_partition hc1 hk17 (by dsimp [k] at hc_p; omega)
            hEA_card hEB_card hAB_union (by rw [hEA_sum]; dsimp [s₂, k] at hs₂_le ⊢; omega)
            (by rw [hEA_sum, hEB_sum, hM₁_sum]; omega)

/-! ### 5. Combined Low-Copies Theorem ($0 \le c \le 2m + 1$) -/

/-- For every double star `SimpleGraph.doubleStar a b` with `1 ≤ a ≤ b` and every `c : ℕ`
satisfying `c ≤ 2 * (a + b + 1) + 1` and `(c : ℤ) ≤ tauZero (a + b + 1)`, the disjoint union
`unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic. -/
theorem isAntimagic_doubleStar_unionThreePaths_of_le_two_mul_add_one {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hc_lin : c ≤ 2 * (a + b + 1) + 1)
    (hc_quad : (c : ℤ) ≤ tauZero (a + b + 1)) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  match c with
  | 0 => exact isAntimagic_doubleStar_unionThreePaths_zero ha hab
  | 1 => exact isAntimagic_doubleStar_unionThreePaths_one ha hab
  | 2 => exact isAntimagic_doubleStar_unionThreePaths_two ha hab
  | 3 =>
    exact isAntimagic_doubleStar_unionThreePaths_three ha hab
      (four_le_of_three_le_le_tauZero (by omega) hc_quad)
  | 4 =>
    exact isAntimagic_doubleStar_unionThreePaths_four ha hab
      (four_le_of_three_le_le_tauZero (by omega) hc_quad)
  | 5 =>
    exact isAntimagic_doubleStar_unionThreePaths_five ha hab
      (four_le_of_three_le_le_tauZero (by omega) hc_quad)
  | c' + 6 =>
    exact isAntimagic_doubleStar_unionThreePaths_of_six_le_le_two_mul_add_one ha hab (by omega)
      hc_lin hc_quad

end Papers.arxiv_2503_15296

end
