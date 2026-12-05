module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Papers.arxiv_2512_14403.Defs
public import Papers.arxiv_2512_14403.OddModifiedIneq
public import Papers.arxiv_2512_14403.TightFamilies

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_14403.MainTheorem
import Papers.arxiv_2512_14403.Parallelepiped
import Papers.arxiv_2512_14403.Preliminary

/-!
# Equality Witnesses and Non-Vacuity Instantiations for Exponential Freiman Dimension

This module formalizes the Theorem 1.2 equality witnesses across all three
dimension regimes and concrete non-vacuity instantiations of Theorem 1.1,
the $d \ge 12$ strict doubling corollary (`card_add_self_gt_const_mul_card`), and the Section 5.2
modified strong inequalities in *On
exponential Freiman dimension* (`arXiv:2512.14403`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_14403.mainIneq_tight_le_five`,
  `Papers.arxiv_2512_14403.mainIneq_tight_even`,
  `Papers.arxiv_2512_14403.mainIneq_tight_odd`: equality witnesses for Theorem 1.2 in the
  three regimes $1 \le d \le 5$, even $d \ge 6$, and odd $d \ge 7$.
* `Papers.arxiv_2512_14403.thm_Cd_main_nonvacuity`: concrete non-vacuity checks of Theorem 1.1
  on `tightFamilyOne 3 2`, `tightFamilyEven 3 2`, and `tightFamilyOdd 3 2`.
* `Papers.arxiv_2512_14403.card_add_self_gt_const_mul_card_nonvacuity`: concrete non-vacuity
  instantiation of `card_add_self_gt_const_mul_card` in the $d \ge 12$ regime on
  `tightFamilyEven 6 2` ($d = 12$).
* `Papers.arxiv_2512_14403.modifiedStrongIneq_nonvacuity`: concrete non-degenerate
  `ValidCubeSeq` witnesses for `strongIneq3` ($d = 7, k = 5$) and `strongIneq4`
  ($d = 9, k = 7, t = 4$).

## Source correspondence

From `A+A_cubes_arxiv.tex`:
* Section 1, line 339: `mainIneq_tight_le_five`, `mainIneq_tight_even`,
  `mainIneq_tight_odd`.
* Section 1, lines 251--265: `thm_Cd_main_nonvacuity`.
* Section 1, lines 299--301: `card_add_self_gt_const_mul_card_nonvacuity`.
* Section 5.2:
  `modifiedStrongIneq_nonvacuity`.

## Source notes

None (note that in `TightFamilies`, the paper writes $N \in \mathbb{N}$ for positive integers
$N \ge 1$, as opposed to $\mathbb{N}_0$; in `tightFamilyOne` the dimension equals $d$ for $N \ge 1$,
while for $N = 0$ the last coordinate collapses to $\{0\}$).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2512_14403

/-! ### Section 1: Equality Witnesses for Theorem 1.2 -/

private theorem toGrid_add_ne_two_of_eq_zero {k : ℕ} {u v : Fin k → Fin 2} {i : Fin k}
    (h : u i = 0 ∨ v i = 0) : (toGrid u + toGrid v) i ≠ 2 := by
  intro h2
  have hval := congrArg Fin.val h2
  rw [toGrid_add_apply] at hval
  have hu : (u i).val < 2 := (u i).2
  have hv : (v i).val < 2 := (v i).2
  change (u i).val + (v i).val = 2 at hval
  rcases h with hu0 | hv0
  · rw [hu0] at hval
    change 0 + (v i).val = 2 at hval
    omega
  · rw [hv0] at hval
    change (u i).val + 0 = 2 at hval
    omega

private theorem toGrid_add_zero_iff_eq {k : ℕ} {u v : Fin k → Fin 2} {i : Fin k} :
    (toGrid u + toGrid v) i = 0 ↔ u i = 0 ∧ v i = 0 := by
  constructor
  · intro h0
    have hval := congrArg Fin.val h0
    rw [toGrid_add_apply] at hval
    change (u i).val + (v i).val = 0 at hval
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨hu, hv⟩
    ext
    rw [toGrid_add_apply, hu, hv]
    rfl

/-- Equality witness for Theorem 1.2 when $1 \le d \le 5$: $k = d - 1$, $x_u = 1$ for all $u$,
and $y_w = 2$ for all $w$. -/
theorem mainIneq_tight_le_five {d : ℕ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5) :
    let x : (Fin (d - 1) → Fin 2) → ℝ := fun _ ↦ 1
    let y : (Fin (d - 1) → Fin 3) → ℝ := fun _ ↦ 2
    ValidCubeSeq (d - 1) x y ∧
      expFreimanConst d * ∑ u : Fin (d - 1) → Fin 2, (x u) ^ (d - (d - 1)) =
        ∑ w : Fin (d - 1) → Fin 3, (y w) ^ (d - (d - 1)) := by
  intro x y
  refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ _ ↦ le_rfl⟩,
    ?_⟩
  have hpow : d - (d - 1) = 1 := by omega
  rw [hpow, expFreimanConst_of_le_five hd5]
  simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, x, y]
  push_cast
  have h32 : ((3 : ℝ) / 2) ^ (d - 1) * (2 : ℝ) ^ (d - 1) = (3 : ℝ) ^ (d - 1) := by
    rw [← mul_pow]
    norm_num
  rw [mul_assoc, h32, mul_comm]

/-- Equality witness for Theorem 1.2 when $d = 2m \ge 6$ is even: $k = m$, $x_0 = 1$ and
$x_u = 0$ for $u \ne 0$. -/
theorem mainIneq_tight_even {m : ℕ} (hm : 3 ≤ m) :
    let x : (Fin m → Fin 2) → ℝ := fun u ↦ if u = 0 then 1 else 0
    let y : (Fin m → Fin 3) → ℝ := fun w ↦
      if w = 0 then 2 else if ∀ i, w i ≠ 2 then 1 else 0
    ValidCubeSeq m x y ∧
      expFreimanConst (2 * m) * ∑ u : Fin m → Fin 2, (x u) ^ (2 * m - m) =
        ∑ w : Fin m → Fin 3, (y w) ^ (2 * m - m) := by
  intro x y
  have hvalid : ValidCubeSeq m x y := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u; dsimp [x]; split_ifs <;> norm_num
    · intro w; dsimp [y]; split_ifs <;> norm_num
    · intro u v
      dsimp [x, y]
      have hy0 : ∀ w : Fin m → Fin 3,
          (0 : ℝ) ≤ if w = 0 then 2 else if ∀ i, w i ≠ 2 then 1 else 0 := by
        intro w; split_ifs <;> norm_num
      have hy1 : ∀ w : Fin m → Fin 3, (∀ i, w i ≠ 2) →
          (1 : ℝ) ≤ if w = 0 then 2 else if ∀ i, w i ≠ 2 then 1 else 0 := by
        intro w hw; split_ifs <;> norm_num
      by_cases hu : u = 0 <;> by_cases hv : v = 0
      · have hw0 : toGrid u + toGrid v = 0 := by
          funext i
          exact toGrid_add_zero_iff_eq.mpr ⟨congrFun hu i, congrFun hv i⟩
        have hx : (if u = 0 then (1 : ℝ) else 0) + (if v = 0 then 1 else 0) = 2 := by
          simp [hu, hv]; norm_num
        rw [hx, ite_eq_left_iff.mpr fun h ↦ absurd hw0 h]
      · have hne2 : ∀ i, (toGrid u + toGrid v) i ≠ 2 := fun i ↦
          toGrid_add_ne_two_of_eq_zero (Or.inl (congrFun hu i))
        have hx : (if u = 0 then (1 : ℝ) else 0) + (if v = 0 then 1 else 0) = 1 := by
          simp [hu, hv]
        rw [hx]
        exact hy1 _ hne2
      · have hne2 : ∀ i, (toGrid u + toGrid v) i ≠ 2 := fun i ↦
          toGrid_add_ne_two_of_eq_zero (Or.inr (congrFun hv i))
        have hx : (if u = 0 then (1 : ℝ) else 0) + (if v = 0 then 1 else 0) = 1 := by
          simp [hu, hv]
        rw [hx]
        exact hy1 _ hne2
      · have hx : (if u = 0 then (1 : ℝ) else 0) + (if v = 0 then 1 else 0) = 0 := by
          simp [hu, hv]
        rw [hx]
        exact hy0 _
    · intro u v huv
      dsimp [x]
      split_ifs with hv hu hu
      · exact le_rfl
      · exfalso
        apply hu
        funext i
        have hi := huv i
        rw [hv, Pi.zero_apply] at hi
        exact Fin.le_zero_iff.mp hi
      · norm_num
      · exact le_rfl
  refine ⟨hvalid, ?_⟩
  have hsub : 2 * m - m = m := by omega
  rw [hsub, expFreimanConst_two_mul hm]
  have hsum_x : ∑ u : Fin m → Fin 2, (x u) ^ m = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [x]
    · intro u _ hu
      simp [x, hu, zero_pow (by omega : m ≠ 0)]
    · simp
  let B : Finset (Fin m → Fin 3) :=
    Finset.univ.filter fun w : Fin m → Fin 3 ↦ ∀ i, w i ≠ 2
  have hB_card : B.card = 2 ^ m := by
    have heq : B = Fintype.piFinset (fun _ : Fin m ↦ ({0, 1} : Finset (Fin 3))) := by
      ext w
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_insert, Finset.mem_singleton]
      refine forall_congr' fun i ↦ ?_
      rw [Fin.ext_iff, Fin.ext_iff, ne_eq, Fin.ext_iff]
      have hlt := (w i).2
      change (w i).val ≠ 2 ↔ (w i).val = 0 ∨ (w i).val = 1
      omega
    have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h01]
  have h0B : (0 : Fin m → Fin 3) ∈ B := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    change (0 : Fin 3) ≠ 2
    decide
  have hsum_y : ∑ w : Fin m → Fin 3, (y w) ^ m = (2 : ℝ) ^ m + ((2 : ℝ) ^ m - 1) := by
    have hsupp : ∑ w : Fin m → Fin 3, (y w) ^ m = ∑ w ∈ B, (y w) ^ m := by
      refine (Finset.sum_subset (Finset.subset_univ B) ?_).symm
      intro w _ hwB
      rw [Finset.mem_filter] at hwB
      have hnot : ¬ ∀ i, w i ≠ 2 := fun h ↦ hwB ⟨Finset.mem_univ _, h⟩
      have hw0 : w ≠ 0 := fun h0 ↦ hnot fun i ↦ by
        rw [h0]
        change (0 : Fin 3) ≠ 2
        decide
      dsimp only [y]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_pow (by omega : m ≠ 0)]
    rw [hsupp, ← Finset.add_sum_erase B (fun w ↦ (y w) ^ m) h0B]
    have hy0 : (y 0) ^ m = (2 : ℝ) ^ m := by simp [y]
    have hrest : ∑ w ∈ B.erase 0, (y w) ^ m = (2 : ℝ) ^ m - 1 := by
      have hcongr : ∑ w ∈ B.erase 0, (y w) ^ m = ∑ _w ∈ B.erase 0, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hne : w ≠ 0 := Finset.ne_of_mem_erase hw
        have hmem : ∀ i, w i ≠ 2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
        dsimp only [y]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_left_iff.mpr fun h ↦ absurd hmem h, one_pow]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem h0B, hB_card, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Nat.one_le_pow m 2 (by omega))]
      push_cast
      rfl
    rw [hy0, hrest]
  rw [hsum_x, hsum_y, pow_succ']
  ring

/-- Equality witness for Theorem 1.2 when $d = 2m + 1 \ge 7$ is odd: $k = m + 1$,
$x_0 = x_{e_0} = 1$, and $x_u = 0$ for all other $u$. -/
theorem mainIneq_tight_odd {m : ℕ} (hm : 3 ≤ m) :
    let e₀ : Fin (m + 1) → Fin 2 := basisVec 0
    let x : (Fin (m + 1) → Fin 2) → ℝ := fun u ↦ if u = 0 ∨ u = e₀ then 1 else 0
    let y : (Fin (m + 1) → Fin 3) → ℝ := fun w ↦
      if ∀ i : Fin (m + 1), i ≠ 0 → w i = 0 then 2
      else if ∀ i : Fin (m + 1), i ≠ 0 → w i ≠ 2 then 1 else 0
    ValidCubeSeq (m + 1) x y ∧
      expFreimanConst (2 * m + 1) * ∑ u : Fin (m + 1) → Fin 2, (x u) ^ (2 * m + 1 - (m + 1)) =
        ∑ w : Fin (m + 1) → Fin 3, (y w) ^ (2 * m + 1 - (m + 1)) := by
  intro e₀ x y
  have he₀_tail : ∀ i : Fin (m + 1), i ≠ 0 → e₀ i = 0 := fun i hi ↦ basisVec_of_ne hi
  have hmem_iff : ∀ u : Fin (m + 1) → Fin 2,
      (u = 0 ∨ u = e₀) ↔ ∀ i : Fin (m + 1), i ≠ 0 → u i = 0 := by
    intro u
    constructor
    · rintro (rfl | rfl) i hi
      · rfl
      · exact he₀_tail i hi
    · intro htail
      have hlt := (u 0).2
      have hval : (u 0).val = 0 ∨ (u 0).val = 1 := by omega
      rcases hval with h0 | h1
      · left
        funext i
        by_cases hi : i = 0
        · subst hi; exact Fin.ext (by simpa using h0)
        · exact htail i hi
      · right
        funext i
        by_cases hi : i = 0
        · subst hi
          apply Fin.ext
          simp only [e₀, basisVec_self, Fin.val_one]
          exact h1
        · rw [htail i hi, he₀_tail i hi]
  have hvalid : ValidCubeSeq (m + 1) x y := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u; dsimp [x]; split_ifs <;> norm_num
    · intro w; dsimp [y]; split_ifs <;> norm_num
    · intro u v
      dsimp [x, y]
      have hy0 : ∀ w : Fin (m + 1) → Fin 3,
          (0 : ℝ) ≤ if ∀ i, i ≠ 0 → w i = 0 then 2
            else if ∀ i, i ≠ 0 → w i ≠ 2 then 1 else 0 := by
        intro w; split_ifs <;> norm_num
      have hy1 : ∀ w : Fin (m + 1) → Fin 3, (∀ i, i ≠ 0 → w i ≠ 2) →
          (1 : ℝ) ≤ if ∀ i, i ≠ 0 → w i = 0 then 2
            else if ∀ i, i ≠ 0 → w i ≠ 2 then 1 else 0 := by
        intro w hw; split_ifs <;> norm_num
      have hy2 : ∀ w : Fin (m + 1) → Fin 3, (∀ i, i ≠ 0 → w i = 0) →
          (2 : ℝ) ≤ if ∀ i, i ≠ 0 → w i = 0 then 2
            else if ∀ i, i ≠ 0 → w i ≠ 2 then 1 else 0 := by
        intro w hw
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      by_cases hu : u = 0 ∨ u = e₀ <;> by_cases hv : v = 0 ∨ v = e₀
      · have hw0 : ∀ i : Fin (m + 1), i ≠ 0 → (toGrid u + toGrid v) i = 0 := fun i hi ↦
          toGrid_add_zero_iff_eq.mpr ⟨(hmem_iff u).mp hu i hi, (hmem_iff v).mp hv i hi⟩
        have hx : (if u = 0 ∨ u = e₀ then (1 : ℝ) else 0) +
            (if v = 0 ∨ v = e₀ then 1 else 0) = 2 := by
          simp [hu, hv]; norm_num
        rw [hx]
        exact hy2 _ hw0
      · have hne2 : ∀ i, i ≠ 0 → (toGrid u + toGrid v) i ≠ 2 := fun i hi ↦
          toGrid_add_ne_two_of_eq_zero (Or.inl ((hmem_iff u).mp hu i hi))
        have hx : (if u = 0 ∨ u = e₀ then (1 : ℝ) else 0) +
            (if v = 0 ∨ v = e₀ then 1 else 0) = 1 := by
          simp [hu, hv]
        rw [hx]
        exact hy1 _ hne2
      · have hne2 : ∀ i, i ≠ 0 → (toGrid u + toGrid v) i ≠ 2 := fun i hi ↦
          toGrid_add_ne_two_of_eq_zero (Or.inr ((hmem_iff v).mp hv i hi))
        have hx : (if u = 0 ∨ u = e₀ then (1 : ℝ) else 0) +
            (if v = 0 ∨ v = e₀ then 1 else 0) = 1 := by
          simp [hu, hv]
        rw [hx]
        exact hy1 _ hne2
      · have hx : (if u = 0 ∨ u = e₀ then (1 : ℝ) else 0) +
            (if v = 0 ∨ v = e₀ then 1 else 0) = 0 := by
          simp [hu, hv]
        rw [hx]
        exact hy0 _
    · intro u v huv
      dsimp [x]
      split_ifs with hv hu hu
      · exact le_rfl
      · exfalso
        apply hu
        rw [hmem_iff]
        intro i hi
        have hle := huv i
        rw [(hmem_iff v).mp hv i hi] at hle
        exact Fin.le_zero_iff.mp hle
      · norm_num
      · exact le_rfl
  refine ⟨hvalid, ?_⟩
  have hsub : 2 * m + 1 - (m + 1) = m := by omega
  rw [hsub, expFreimanConst_two_mul_add_one hm]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [e₀] at h0
  have hsum_x : ∑ u : Fin (m + 1) → Fin 2, (x u) ^ m = 2 := by
    have hsub_x : ({0, e₀} : Finset (Fin (m + 1) → Fin 2)) ⊆ Finset.univ := Finset.subset_univ _
    have hzero : ∀ u ∈ (Finset.univ : Finset (Fin (m + 1) → Fin 2)),
        u ∉ ({0, e₀} : Finset (Fin (m + 1) → Fin 2)) → (x u) ^ m = 0 := by
      intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [x, hu.1, hu.2, zero_pow (by omega : m ≠ 0)]
    rw [← Finset.sum_subset hsub_x hzero, Finset.sum_pair he₀_ne.symm]
    simp [x]
    norm_num
  let A : Finset (Fin (m + 1) → Fin 3) :=
    Finset.univ.filter fun w : Fin (m + 1) → Fin 3 ↦ ∀ i : Fin (m + 1), i ≠ 0 → w i = 0
  let B : Finset (Fin (m + 1) → Fin 3) :=
    Finset.univ.filter fun w : Fin (m + 1) → Fin 3 ↦ ∀ i : Fin (m + 1), i ≠ 0 → w i ≠ 2
  have hAB : A ⊆ B := by
    intro w hw
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro i hi
    rw [hw i hi]
    decide
  have hA_card : A.card = 3 := by
    have heq : A = Fintype.piFinset (fun i : Fin (m + 1) ↦
        if i = 0 then (Finset.univ : Finset (Fin 3)) else ({0} : Finset (Fin 3))) := by
      ext w
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      refine forall_congr' fun i ↦ ?_
      by_cases hi : i = 0 <;> simp [hi]
    rw [heq, Fintype.card_piFinset,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    have h0 : (if (0 : Fin (m + 1)) = 0 then (Finset.univ : Finset (Fin 3))
        else ({0} : Finset (Fin 3))).card = 3 := by simp
    have hrest : ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
        (if i = 0 then (Finset.univ : Finset (Fin 3)) else ({0} : Finset (Fin 3))).card = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [h0, hrest, mul_one]
  have hB_card : B.card = 3 * 2 ^ m := by
    have heq : B = Fintype.piFinset (fun i : Fin (m + 1) ↦
        if i = 0 then (Finset.univ : Finset (Fin 3)) else ({0, 1} : Finset (Fin 3))) := by
      ext w
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      refine forall_congr' fun i ↦ ?_
      by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw
          have hne : (w i).val ≠ 2 := fun hc ↦ hw hi (Fin.ext hc)
          have hlt := (w i).2
          have hval : (w i).val = 0 ∨ (w i).val = 1 := by omega
          rcases hval with h0 | h1
          · left; exact Fin.ext h0
          · right; exact Fin.ext h1
        · rintro (h0 | h1) _
          · rw [h0]; decide
          · rw [h1]; decide
    rw [heq, Fintype.card_piFinset,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    have h0 : (if (0 : Fin (m + 1)) = 0 then (Finset.univ : Finset (Fin 3))
        else ({0, 1} : Finset (Fin 3))).card = 3 := by simp
    have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hrest : ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
        (if i = 0 then (Finset.univ : Finset (Fin 3))
         else ({0, 1} : Finset (Fin 3))).card = 2 ^ m := by
      have hcongr : ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
          (if i = 0 then (Finset.univ : Finset (Fin 3)) else ({0, 1} : Finset (Fin 3))).card =
          ∏ _i ∈ Finset.univ.erase (0 : Fin (m + 1)), 2 := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [Finset.ne_of_mem_erase hi, h01]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (m + 1))),
        Finset.card_univ, Fintype.card_fin]
      simp
    rw [h0, hrest]
  have hsum_y : ∑ w : Fin (m + 1) → Fin 3, (y w) ^ m =
      3 * (2 : ℝ) ^ m + (3 * (2 : ℝ) ^ m - 3) := by
    have hsupp : ∑ w : Fin (m + 1) → Fin 3, (y w) ^ m = ∑ w ∈ B, (y w) ^ m := by
      refine (Finset.sum_subset (Finset.subset_univ B) ?_).symm
      intro w _ hwB
      rw [Finset.mem_filter] at hwB
      have hnotB : ¬ ∀ i : Fin (m + 1), i ≠ 0 → w i ≠ 2 := fun h ↦ hwB ⟨Finset.mem_univ _, h⟩
      have hnotA : ¬ ∀ i : Fin (m + 1), i ≠ 0 → w i = 0 := fun hA ↦
        hwB ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hAB (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hA⟩))).2⟩
      dsimp only [y]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotA,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnotB, zero_pow (by omega : m ≠ 0)]
    rw [hsupp, ← Finset.sum_sdiff hAB]
    have hA_sum : ∑ w ∈ A, (y w) ^ m = 3 * (2 : ℝ) ^ m := by
      have hcongr : ∑ w ∈ A, (y w) ^ m = ∑ _w ∈ A, (2 : ℝ) ^ m := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwA : ∀ i : Fin (m + 1), i ≠ 0 → w i = 0 := (Finset.mem_filter.mp hw).2
        dsimp only [y]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hwA h]
      rw [hcongr, Finset.sum_const, hA_card, nsmul_eq_mul]
      norm_num
    have hsdiff_sum : ∑ w ∈ B \ A, (y w) ^ m = 3 * (2 : ℝ) ^ m - 3 := by
      have hcongr : ∑ w ∈ B \ A, (y w) ^ m = ∑ _w ∈ B \ A, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hw
        have hwA : ¬ ∀ i : Fin (m + 1), i ≠ 0 → w i = 0 := fun h ↦ hw.2 ⟨Finset.mem_univ _, h⟩
        dsimp only [y]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwA,
          ite_eq_left_iff.mpr fun h ↦ absurd hw.1.2 h, one_pow]
      have hle : 3 ≤ 3 * 2 ^ m := by
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
        omega
      rw [hcongr, Finset.sum_const, Finset.card_sdiff_of_subset hAB, hB_card, hA_card,
        nsmul_eq_mul, mul_one, Nat.cast_sub hle]
      push_cast
      rfl
    rw [add_comm, hA_sum, hsdiff_sum]
  rw [hsum_x, hsum_y]
  ring

/-! ### Section 2: Non-Vacuity Instantiations of Theorem 1.1 -/

/-- Non-vacuity check for Theorem 1.1 (`thm_Cd_main`): concrete instantiations on
`tightFamilyOne 3 2` ($d = 3$), `tightFamilyEven 3 2` ($d = 6$), and
`tightFamilyOdd 3 2` ($d = 7$). -/
theorem thm_Cd_main_nonvacuity :
    (expFreimanDim (tightFamilyOne 3 2) = 3 ∧
      expFreimanConst 3 * (((tightFamilyOne 3 2).card : ℝ) - 2 ^ 3) + 3 ^ 3 ≤
        ((tightFamilyOne 3 2 + tightFamilyOne 3 2).card : ℝ)) ∧
    (expFreimanDim (tightFamilyEven 3 2) = 6 ∧
      expFreimanConst 6 * (((tightFamilyEven 3 2).card : ℝ) - 2 ^ 6) + 3 ^ 6 ≤
        ((tightFamilyEven 3 2 + tightFamilyEven 3 2).card : ℝ)) ∧
    (expFreimanDim (tightFamilyOdd 3 2) = 7 ∧
      expFreimanConst 7 * (((tightFamilyOdd 3 2).card : ℝ) - 2 ^ 7) + 3 ^ 7 ≤
        ((tightFamilyOdd 3 2 + tightFamilyOdd 3 2).card : ℝ)) := by
  have h1 : expFreimanDim (tightFamilyOne 3 2) = 3 :=
    tightFamilyOne_expFreimanDim (by omega)
  have h2 : expFreimanDim (tightFamilyEven 3 2) = 6 :=
    tightFamilyEven_expFreimanDim 3 2
  have h3 : expFreimanDim (tightFamilyOdd 3 2) = 7 :=
    tightFamilyOdd_expFreimanDim 3 2
  exact ⟨⟨h1, thm_Cd_main (by omega) h1⟩,
    ⟨h2, thm_Cd_main (by omega) h2⟩,
    ⟨h3, thm_Cd_main (by omega) h3⟩⟩

/-- Non-vacuity check for the $d \ge 12$ strict doubling corollary
(`card_add_self_gt_const_mul_card`): concrete instantiation on `tightFamilyEven 6 2` ($d = 12$).
-/
theorem card_add_self_gt_const_mul_card_nonvacuity :
    expFreimanDim (tightFamilyEven 6 2) = 12 ∧
      expFreimanConst 12 * ((tightFamilyEven 6 2).card : ℝ) <
        ((tightFamilyEven 6 2 + tightFamilyEven 6 2).card : ℝ) := by
  have hdim : expFreimanDim (tightFamilyEven 6 2) = 12 :=
    tightFamilyEven_expFreimanDim 6 2
  exact ⟨hdim, card_add_self_gt_const_mul_card (by omega) hdim⟩

private theorem validCubeSeq_head_two {k : ℕ} :
    ValidCubeSeq k (fun u : Fin k → Fin 2 ↦ if u = 0 then (2 : ℝ) else 1) (fun _ ↦ 4) := by
  refine ⟨fun u ↦ by split_ifs <;> norm_num, fun _ ↦ by norm_num,
    fun u v ↦ by split_ifs <;> norm_num, fun u v huv ↦ ?_⟩
  split_ifs with hv hu hu
  · exact le_rfl
  · exfalso
    apply hu
    funext i
    have hi := huv i
    rw [hv, Pi.zero_apply] at hi
    exact Fin.le_zero_iff.mp hi
  · norm_num
  · exact le_rfl

/-- Non-vacuity check for the Section 5.2 modified strong inequalities (`strongIneq3` and
`strongIneq4`): non-constant `ValidCubeSeq` witnesses at $(d, k) = (7, 5)$ and
$(d, k, t) = (9, 7, 4)$. -/
theorem modifiedStrongIneq_nonvacuity :
    let x₅ : (Fin 5 → Fin 2) → ℝ := fun u ↦ if u = 0 then 2 else 1
    let y₅ : (Fin 5 → Fin 3) → ℝ := fun _ ↦ 4
    let x₇ : (Fin 7 → Fin 2) → ℝ := fun u ↦ if u = 0 then 2 else 1
    let y₇ : (Fin 7 → Fin 3) → ℝ := fun _ ↦ 4
    (ValidCubeSeq 5 x₅ y₅ ∧
      ∑ s ∈ Finset.range 6, strongCoeffMod3 7 5 s * sliceSum 5 (7 - 5) x₅ s ≤
        ∑ w : Fin 5 → Fin 3, (y₅ w) ^ (7 - 5)) ∧
    (ValidCubeSeq 7 x₇ y₇ ∧
      ∑ s ∈ Finset.range 8, strongCoeffMod4 9 7 4 s * sliceSum 7 (9 - 7) x₇ s ≤
        ∑ w : Fin 7 → Fin 3, (y₇ w) ^ (9 - 7)) := by
  intro x₅ y₅ x₇ y₇
  have h5 : ValidCubeSeq 5 x₅ y₅ := validCubeSeq_head_two
  have h7 : ValidCubeSeq 7 x₇ y₇ := validCubeSeq_head_two
  exact ⟨⟨h5, strongIneq3 (d := 7) (k := 5) (by omega) (by omega) h5⟩,
    ⟨h7, strongIneq4 (d := 9) (k := 7) (t := 4) (by omega) (by omega) (by omega) h7⟩⟩

end Papers.arxiv_2512_14403
