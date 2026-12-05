module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moussa Ahmia, José L. Ramírez, Diego
   Villamizar, "Inversions in Colored Permutations, Derangements, and Involutions",
   arXiv:2505.01550, https://arxiv.org/abs/2505.01550, DOI:
   https://doi.org/10.1016/j.aam.2025.102999. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01550.ColoredLehmer
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Symmetry, Recurrences, Knuth–Netto Formula, and Total Colored Inversions

Formalization of Section 3 (except `\ref{MahC}`) and Section 3.1 of Ahmia, Ramírez, and
Villamizar (`arXiv:2505.01550`): symmetry via colored Lehmer-code complementation, the summation
property and recurrence relation (`coloredMahonianZ`), the generalized Knuth–Netto formula via
Euler's pentagonal number theorem, and Section 3.1 identities for `totalColoredInv c n` ($I_{c,n}$).

## Main declarations & source correspondence

* **Symmetry (lines 307–317):** `revColoredLehmerEquiv`, `sum_revColoredLehmerEquiv`,
  `coloredMahonian_symm`.
* **Summation & Recurrence (lines 320–341):** `coloredMahonianZ`, `coloredMahonian_succ_eq_sum`,
  `coloredMahonianZ_eq_sum`, `coloredMahonianZ_recurrence`, `coloredMahonian_recurrence`.
* **Knuth–Netto formula (lines 345–365):** `pentagonal_neg_natCast`, `coloredMahonian_knuth_netto`.
* **Total colored inversions (Section 3.1, lines 434–488):** `totalColoredInv_one`,
  `totalColoredInv_recurrence`, `totalColoredInv_recurrence_rat`,
  `totalColoredInv_succ_via_deletion`, `totalColoredInv_eq`, `totalColoredInv_eq_rat`,
  `eval_derivative_sum_pow_coloredInv`, `totalColoredInv_eq_via_derivative`,
  `totalColoredInv_ratio_int`, `totalColoredInv_ratio_rat`,
  `totalColoredInv_ratio_counterexample_one_two`.

## Formalization Notes

1. **Summation-proof index typo (line 326):** prints $0 \le j < c \cdot i$ instead of
   $0 \le j < c \cdot n$.
2. **Knuth–Netto statement/proof typos (lines 347–363):** line 347 uses summation index $\ell \ge 1$
   with summand variable $j$; lines 355/361/362 print $\binom{n + \ell + 1}{\ell}$ ($\ell \ge 1$)
   instead of $\binom{n + \ell - 1}{\ell}$ ($\ell \ge 0$); lines 358/362 double-count $k = 0$ and
   duplicate negative $k$ in the pentagonal series.
3. **Ratio corollary singularity at `(1, 2)` (lines 486–488):** denominator $(n - 1)(c n - 2)$
   vanishes at `(1, 2)` while $I_{1,1} = 0$ and $I_{1,2} = 1$. Cleared `totalColoredInv_ratio_int`
   holds for all `2 ≤ n`; `totalColoredInv_ratio_rat` requires `2 < c * n`.
-/

public section

namespace Papers.arxiv_2505_01550

namespace ColoredPerm

section Symmetry

private lemma two_mul_choose_two_succ (n : ℕ) : 2 * (n + 1).choose 2 = n * (n + 1) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n,
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]

private lemma sum_fin_add_one (n : ℕ) : ∑ i : Fin n, (i.val + 1) = (n + 1).choose 2 := by
  have h : 2 * ∑ i : Fin n, (i.val + 1) = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, mul_add]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]; ring
  have h2 := two_mul_choose_two_succ n; omega

private lemma le_choose_two_succ (n : ℕ) : n ≤ (n + 1).choose 2 := by
  rw [← sum_fin_add_one]
  exact le_trans (by simp) (Finset.sum_le_sum fun i _ ↦ Nat.succ_pos i.val)

private lemma sum_fin_pred_mul_add_one {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    ∑ i : Fin n, (c * (i.val + 1) - 1) = (c - 1) * n + c * n.choose 2 := by
  have hsum : ∑ i : Fin n, (c * (i.val + 1) - 1) + n = ∑ i : Fin n, c * (i.val + 1) := by
    calc ∑ i : Fin n, (c * (i.val + 1) - 1) + n
        = ∑ i : Fin n, (c * (i.val + 1) - 1 + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ i : Fin n, c * (i.val + 1) := Finset.sum_congr rfl fun i _ ↦
          Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos hc (Nat.succ_pos i.val)))
  have hcn : c * n = (c - 1) * n + n := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hc)]
  rw [← Finset.mul_sum, sum_fin_add_one, Nat.choose_succ_succ' n 1, Nat.choose_one_right, mul_add,
    hcn] at hsum
  rw [show (1 + 1 : ℕ) = 2 from rfl] at hsum; omega

/-- Complement involution on `ColoredLehmerCode c n` sending `ℓ i` to `c * (i.val + 1) - 1 - ℓ i`.
-/
def revColoredLehmerEquiv (c n : ℕ) (hc : 1 ≤ c) :
    ColoredLehmerCode c n ≃ ColoredLehmerCode c n where
  toFun ℓ := ⟨fun i ↦ c * (i.val + 1) - 1 - ℓ.1 i, fun i ↦ by
    have := Nat.mul_pos hc (Nat.add_pos_right i.val Nat.one_pos); dsimp only; omega⟩
  invFun ℓ := ⟨fun i ↦ c * (i.val + 1) - 1 - ℓ.1 i, fun i ↦ by
    have := Nat.mul_pos hc (Nat.add_pos_right i.val Nat.one_pos); dsimp only; omega⟩
  left_inv ℓ := Subtype.ext (funext fun i ↦ by have := ℓ.2 i; dsimp only; omega)
  right_inv ℓ := Subtype.ext (funext fun i ↦ by have := ℓ.2 i; dsimp only; omega)

@[simp, grind =] theorem revColoredLehmerEquiv_apply_val (c n : ℕ) (hc : 1 ≤ c)
    (ℓ : ColoredLehmerCode c n) (i : Fin n) :
    (revColoredLehmerEquiv c n hc ℓ).1 i = c * (i.val + 1) - 1 - ℓ.1 i := by rfl

theorem revColoredLehmerEquiv_symm (c n : ℕ) (hc : 1 ≤ c) :
    (revColoredLehmerEquiv c n hc).symm = revColoredLehmerEquiv c n hc := by rfl

/-- Entry-sum upper bound for colored Lehmer codes: $\sum \ell_i \le (c - 1) n + c \binom{n}{2}$.
-/
theorem sum_coloredLehmerCode_le {c n : ℕ} (hc : 1 ≤ c) (ℓ : ColoredLehmerCode c n) :
    ∑ i : Fin n, ℓ.1 i ≤ (c - 1) * n + c * n.choose 2 := by
  rw [← sum_fin_pred_mul_add_one hc n]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (ℓ.2 i)

/-- Sum of entries under `revColoredLehmerEquiv`. -/
theorem sum_revColoredLehmerEquiv (c n : ℕ) (hc : 1 ≤ c) (ℓ : ColoredLehmerCode c n) :
    ∑ i : Fin n, (revColoredLehmerEquiv c n hc ℓ).1 i =
      (c - 1) * n + c * n.choose 2 - ∑ i : Fin n, ℓ.1 i := by
  have hadd : ∑ i : Fin n, (revColoredLehmerEquiv c n hc ℓ).1 i + ∑ i : Fin n, ℓ.1 i =
      (c - 1) * n + c * n.choose 2 := by
    rw [← Finset.sum_add_distrib, ← sum_fin_pred_mul_add_one hc n]
    exact Finset.sum_congr rfl fun i _ ↦ by have := ℓ.2 i; simp; omega
  omega

/-- Symmetry of colored Mahonian numbers:
$i_c(n, k) = i_c(n, (c - 1) n + c \binom{n}{2} - k)$ for $1 \le c$ and
$k \le (c - 1) n + c \binom{n}{2}$. -/
theorem coloredMahonian_symm {c n k : ℕ} (hc : 1 ≤ c)
    (hk : k ≤ (c - 1) * n + c * n.choose 2) :
    coloredMahonian c n k = coloredMahonian c n ((c - 1) * n + c * n.choose 2 - k) := by
  rw [← card_coloredLehmerCodeOfSum, ← card_coloredLehmerCodeOfSum]
  refine Finset.card_bij (fun ℓ _ ↦ revColoredLehmerEquiv c n hc ℓ) ?_ ?_ ?_
  · intro ℓ hℓ; rw [mem_coloredLehmerCodeOfSum_iff] at hℓ ⊢; rw [sum_revColoredLehmerEquiv, hℓ]
  · exact fun _ _ _ _ heq ↦ (revColoredLehmerEquiv c n hc).injective heq
  · intro ℓ' hℓ'; rw [mem_coloredLehmerCodeOfSum_iff] at hℓ'
    refine ⟨revColoredLehmerEquiv c n hc ℓ', ?_, (revColoredLehmerEquiv c n hc).left_inv ℓ'⟩
    rw [mem_coloredLehmerCodeOfSum_iff, sum_revColoredLehmerEquiv, hℓ']; omega

end Symmetry

section SummationAndRecurrence

/-- Integer-indexed colored Mahonian number, equal to `0` for negative `k`. -/
def coloredMahonianZ (c n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (coloredMahonian c n k.toNat : ℤ) else 0

theorem coloredMahonianZ_def (c n : ℕ) (k : ℤ) :
    coloredMahonianZ c n k = if 0 ≤ k then (coloredMahonian c n k.toNat : ℤ) else 0 := by rfl

@[simp, grind =] theorem coloredMahonianZ_ofNat (c n k : ℕ) :
    coloredMahonianZ c n (k : ℤ) = coloredMahonian c n k := by simp [coloredMahonianZ_def]

@[simp, grind =] theorem coloredMahonianZ_neg (c n : ℕ) {k : ℤ} (hk : k < 0) :
    coloredMahonianZ c n k = 0 := by
  rw [coloredMahonianZ_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk.not_ge]

/-- Vanishing of `coloredMahonianZ c n k` above `(c - 1) * n + c * n.choose 2` (`1 ≤ c`). -/
theorem coloredMahonianZ_eq_zero_of_lt {c n : ℕ} (hc : 1 ≤ c) {k : ℤ}
    (hk : ((c - 1) * n + c * n.choose 2 : ℤ) < k) : coloredMahonianZ c n k = 0 := by
  rw [coloredMahonianZ_def]
  split_ifs with h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [Int.toNat_natCast, coloredMahonian_eq_zero_of_lt hc (by exact_mod_cast hk), Nat.cast_zero]
  · rfl

private lemma sum_coloredLehmerCodeSuccEquiv_symm (c n : ℕ) (w : Fin (c * (n + 1)))
    (ℓ : ColoredLehmerCode c n) :
    ∑ i : Fin (n + 1), ((coloredLehmerCodeSuccEquiv c n).symm (w, ℓ)).1 i =
      ∑ i : Fin n, ℓ.1 i + w.val := by
  rw [Fin.sum_univ_castSucc]; simp [coloredLehmerCodeSuccEquiv_symm_apply_val]

/-- Summation property on `ℕ`:
$i_c(n + 1, k) = \sum_{j = 0}^{c(n + 1) - 1} [j \le k]\, i_c(n, k - j)$. -/
theorem coloredMahonian_succ_eq_sum (c n k : ℕ) :
    coloredMahonian c (n + 1) k =
      ∑ j ∈ Finset.range (c * (n + 1)), if j ≤ k then coloredMahonian c n (k - j) else 0 := by
  rw [← card_coloredLehmerCodeOfSum, Finset.card_eq_sum_card_fiberwise (f := fun ℓ ↦
    (coloredLehmerCodeSuccEquiv c n ℓ).1.val) (fun ℓ _ ↦ Finset.mem_range.mpr
    (coloredLehmerCodeSuccEquiv c n ℓ).1.isLt)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < c * (n + 1) := Finset.mem_range.mp hj
  split_ifs with hjk
  · rw [← card_coloredLehmerCodeOfSum]
    refine Finset.card_bij (fun ℓ _ ↦ (coloredLehmerCodeSuccEquiv c n ℓ).2) ?_ ?_ ?_
    · intro ℓ hℓ; rcases Finset.mem_filter.mp hℓ with ⟨hℓsum, hℓj⟩
      have hdec := congrArg (fun x : ColoredLehmerCode c (n + 1) ↦ ∑ i : Fin (n + 1), x.1 i)
        ((coloredLehmerCodeSuccEquiv c n).symm_apply_apply ℓ)
      rw [sum_coloredLehmerCodeSuccEquiv_symm, hℓj,
        (mem_coloredLehmerCodeOfSum_iff c (n + 1) k ℓ).mp hℓsum] at hdec
      exact (mem_coloredLehmerCodeOfSum_iff c n (k - j) _).mpr (by omega)
    · exact fun _ h₁ _ h₂ heq ↦ (coloredLehmerCodeSuccEquiv c n).injective (Prod.ext (Fin.ext
        ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)) heq)
    · intro ℓ' hℓ'; let ℓ := (coloredLehmerCodeSuccEquiv c n).symm (⟨j, hj_lt⟩, ℓ')
      have hsum : ∑ i : Fin (n + 1), ℓ.1 i = k := by
        dsimp only [ℓ]; rw [sum_coloredLehmerCodeSuccEquiv_symm,
          (mem_coloredLehmerCodeOfSum_iff c n (k - j) ℓ').mp hℓ', Fin.val_mk]; omega
      refine ⟨ℓ, Finset.mem_filter.mpr
        ⟨(mem_coloredLehmerCodeOfSum_iff c (n + 1) k ℓ).mpr hsum, ?_⟩, ?_⟩ <;> simp [ℓ]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro ℓ hℓ hℓj
    have hdec := congrArg (fun x : ColoredLehmerCode c (n + 1) ↦ ∑ i : Fin (n + 1), x.1 i)
      ((coloredLehmerCodeSuccEquiv c n).symm_apply_apply ℓ)
    rw [sum_coloredLehmerCodeSuccEquiv_symm, hℓj,
      (mem_coloredLehmerCodeOfSum_iff c (n + 1) k ℓ).mp hℓ] at hdec; omega

/-- Summation property on `ℤ` for `1 ≤ n`:
$i_c(n, k) = \sum_{j = 0}^{c n - 1} i_c(n - 1, k - j)$. -/
theorem coloredMahonianZ_eq_sum {n : ℕ} (hn : 1 ≤ n) (c : ℕ) (k : ℤ) :
    coloredMahonianZ c n k =
      ∑ j ∈ Finset.range (c * n), coloredMahonianZ c (n - 1) (k - (j : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  rcases lt_or_ge k 0 with hk | hk
  · rw [coloredMahonianZ_neg _ _ hk, Finset.sum_eq_zero]
    exact fun _ _ ↦ coloredMahonianZ_neg _ _ (by omega)
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [coloredMahonianZ_ofNat, coloredMahonian_succ_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hjr
    · rw [show (r : ℤ) - (j : ℤ) = ((r - j : ℕ) : ℤ) by omega, coloredMahonianZ_ofNat]
    · rw [coloredMahonianZ_neg _ _ (by omega), Nat.cast_zero]

/-- Recurrence relation on `ℤ` for `1 ≤ n`:
$i_c(n, k) = i_c(n, k - 1) + i_c(n - 1, k) - i_c(n - 1, k - c n)$. -/
theorem coloredMahonianZ_recurrence {n : ℕ} (hn : 1 ≤ n) (c : ℕ) (k : ℤ) :
    coloredMahonianZ c n k =
      coloredMahonianZ c n (k - 1) + coloredMahonianZ c (n - 1) k -
        coloredMahonianZ c (n - 1) (k - (c * n : ℤ)) := by
  rw [coloredMahonianZ_eq_sum hn c k, coloredMahonianZ_eq_sum hn c (k - 1)]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero hc.ne' (by omega : n ≠ 0))
    rw [hm, Finset.sum_range_succ' (fun j ↦ coloredMahonianZ c (n - 1) (k - (j : ℤ))) m,
      Finset.sum_range_succ (fun j ↦ coloredMahonianZ c (n - 1) (k - 1 - (j : ℤ))) m]
    have hshift : ∑ j ∈ Finset.range m, coloredMahonianZ c (n - 1) (k - ((j + 1 : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range m, coloredMahonianZ c (n - 1) (k - 1 - (j : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ by push_cast; ring_nf
    have htail : k - 1 - (m : ℤ) = k - (c * n : ℤ) := by
      have : (c * n : ℤ) = (m : ℤ) + 1 := by exact_mod_cast hm
      omega
    rw [Nat.cast_zero, sub_zero, hshift, htail]; ring

/-- Guarded `ℕ` recurrence relation for `1 ≤ n` and `1 ≤ k`:
$i_c(n, k) + [c n \le k]\, i_c(n - 1, k - c n) = i_c(n, k - 1) + i_c(n - 1, k)$. -/
theorem coloredMahonian_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (c : ℕ) :
    coloredMahonian c n k + (if c * n ≤ k then coloredMahonian c (n - 1) (k - c * n) else 0) =
      coloredMahonian c n (k - 1) + coloredMahonian c (n - 1) k := by
  have hz := coloredMahonianZ_recurrence hn c (k : ℤ)
  rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, coloredMahonianZ_ofNat,
    coloredMahonianZ_ofNat, coloredMahonianZ_ofNat] at hz
  by_cases hle : c * n ≤ k
  · rw [show (k : ℤ) - (c * n : ℤ) = ((k - c * n : ℕ) : ℤ) by omega,
      coloredMahonianZ_ofNat] at hz
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]; omega
  · rw [coloredMahonianZ_neg _ _ (by omega)] at hz
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]; omega

/-- Unbranched `ℕ` recurrence relation when `c * n ≤ k` (`1 ≤ n`, `1 ≤ k`). -/
theorem coloredMahonian_recurrence_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {c : ℕ}
    (hcn : c * n ≤ k) :
    coloredMahonian c n k + coloredMahonian c (n - 1) (k - c * n) =
      coloredMahonian c n (k - 1) + coloredMahonian c (n - 1) k := by
  simpa [hcn] using coloredMahonian_recurrence hn hk c

end SummationAndRecurrence

section KnuthNetto

/-- Relation between negative-index and positive-index generalized pentagonal numbers:
$u_{-j} = u_j + j$ for `j : ℕ`. -/
theorem pentagonal_neg_natCast (j : ℕ) : pentagonal (-(j : ℤ)) = pentagonal (j : ℤ) + j := by
  have h1 := two_mul_natCast_pentagonal (j : ℤ)
  have h2 := two_mul_natCast_pentagonal_neg (j : ℤ)
  have : 2 * (pentagonal (-(j : ℤ)) : ℤ) = 2 * (pentagonal (j : ℤ) : ℤ) + 2 * (j : ℤ) := by
    linarith
  omega

/-- Linear lower bound `j ≤ pentagonal (j : ℤ)` for all `j : ℕ`. -/
theorem natCast_le_pentagonal (j : ℕ) : j ≤ pentagonal (j : ℤ) := by
  rcases j with _ | j
  · simp
  · have := two_mul_natCast_pentagonal ((j + 1 : ℕ) : ℤ)
    have : 2 * ((j + 1 : ℕ) : ℤ) ≤ ((j + 1 : ℕ) : ℤ) * (3 * ((j + 1 : ℕ) : ℤ) - 1) := by
      nlinarith
    omega

private lemma coeff_mul_prod_one_sub_X_pow_eq {f : PowerSeries ℤ} {s : Finset ℕ} {m : ℕ}
    (hs : ∀ j ∈ s, m < j + 1) :
    (f * ∏ j ∈ s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (j + 1))).coeff m = f.coeff m := by
  classical
  induction s using Finset.induction generalizing f with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, ← mul_assoc,
      ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)), mul_sub, mul_one, map_sub,
      PowerSeries.coeff_mul_X_pow',
      ite_eq_right_iff.mpr fun h ↦ absurd (hs a (Finset.mem_insert_self a t)) (not_lt.mpr h),
      sub_zero]

private lemma coeff_prod_Icc_one_sub_X_pow_mul {c n m : ℕ} (hc : 1 ≤ c) (hm : m ≤ n) :
    PowerSeries.coeff m (∏ i ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i * c))) =
      PowerSeries.coeff m (PowerSeries.subst ((PowerSeries.X : PowerSeries ℤ) ^ c)
        (PowerSeries.pentagonalSeries ℤ)) := by
  have hc0 : c ≠ 0 := by omega
  have hsubst : ∏ i ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i * c)) =
      PowerSeries.subst ((PowerSeries.X : PowerSeries ℤ) ^ c)
        (∏ i ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ i)) := by
    have hX := PowerSeries.subst_X (R := ℤ) (PowerSeries.HasSubst.X_pow (R := ℤ) hc0)
    rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X_pow hc0), map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [map_sub, map_one, map_pow, PowerSeries.coe_substAlgHom, hX, ← pow_mul, mul_comm]
  rw [hsubst]; simp only [PowerSeries.coeff_subst_X_pow hc0, eq_intCast, Int.cast_id]
  split_ifs with hdvd
  · have hr : m / c ≤ n := (Nat.div_le_self m c).trans hm
    have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ (m / c)
    rw [Filter.eventually_atTop] at hev; obtain ⟨s₀, hs₀⟩ := hev
    let s : Finset ℕ := Finset.range n ∪ s₀
    have hs_eq := hs₀ s Finset.subset_union_right
    have hsplit : ∏ j ∈ s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (j + 1)) =
        (∏ j ∈ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (j + 1))) *
          ∏ j ∈ s \ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (j + 1)) := by
      rw [mul_comm, Finset.prod_sdiff Finset.subset_union_left]
    have hgt : ∀ j ∈ s \ Finset.range n, m / c < j + 1 := fun j hj ↦ by
      have := (Finset.mem_sdiff.mp hj).2; rw [Finset.mem_range, not_lt] at this; omega
    rw [hsplit, coeff_mul_prod_one_sub_X_pow_eq hgt] at hs_eq
    have hset : Finset.Icc 1 n = (Finset.range n).map (addRightEmbedding 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
      exact ⟨fun ⟨h1, hn⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨j, hj, hij⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hset, Finset.prod_map]; simpa using hs_eq
  · rfl

private lemma coeff_invOneSubPow_val {n r : ℕ} (hnr : 1 ≤ n ∨ r = 0) :
    (PowerSeries.invOneSubPow ℤ n).val.coeff r = ((n + r - 1).choose r : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases hnr with h1 | rfl <;> [omega; simp [PowerSeries.invOneSubPow_zero]]
  · rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ n hn, PowerSeries.coeff_mk,
      ← Nat.choose_symm (Nat.le_add_right (n - 1) r), Nat.add_sub_cancel_left,
      show n - 1 + r = n + r - 1 by omega]

private lemma pentagonal_zero : pentagonal 0 = 0 := by rw [pentagonal_def]; decide

private lemma coe_negOnePow_natCast (j : ℕ) : ((j : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ j := by
  rw [Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]; rfl

/-- Generalized **Knuth–Netto formula** for colored Mahonian numbers (`1 ≤ c`, `k ≤ n`). -/
theorem coloredMahonian_knuth_netto {c n k : ℕ} (hc : 1 ≤ c) (hk : k ≤ n) :
    (coloredMahonian c n k : ℤ) = ((n + k - 1).choose k : ℤ) +
      ∑ j ∈ (Finset.Icc 1 k).filter (fun j : ℕ ↦ c * pentagonal (j : ℤ) + c * j ≤ k),
        (-1 : ℤ) ^ j * ((n + k - c * pentagonal (j : ℤ) - c * j - 1).choose
          (k - c * pentagonal (j : ℤ) - c * j) : ℤ) +
      ∑ j ∈ (Finset.Icc 1 k).filter (fun j : ℕ ↦ c * pentagonal (j : ℤ) ≤ k),
        (-1 : ℤ) ^ j * ((n + k - c * pentagonal (j : ℤ) - 1).choose
          (k - c * pentagonal (j : ℤ)) : ℤ) := by
  let S : PowerSeries ℤ := ∑ m ∈ Finset.range ((c - 1) * n + c * n.choose 2 + 1),
    (coloredMahonian c n m : PowerSeries ℤ) * PowerSeries.X ^ m
  have hScoeff : S.coeff k = (coloredMahonian c n k : ℤ) := by
    simp only [S, map_sum, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_X_pow]
    by_cases hkb : k < (c - 1) * n + c * n.choose 2 + 1
    · simp [hkb]
    · rw [Finset.sum_eq_zero, coloredMahonian_eq_zero_of_lt hc (by omega), Nat.cast_zero]
      intro m hm; have := Finset.mem_range.mp hm
      rw [ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
  have hS_eq : S = (PowerSeries.invOneSubPow ℤ n).val *
      ∏ i ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i * c)) := by
    have hinv := congrArg ((PowerSeries.invOneSubPow ℤ n).val * ·) (by
      simpa [S] using one_sub_pow_mul_sum_coloredMahonian_mul_pow
        (PowerSeries.X : PowerSeries ℤ) c n hc)
    rwa [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
      (PowerSeries.invOneSubPow ℤ n).val_inv, one_mul] at hinv
  let E : PowerSeries ℤ := PowerSeries.subst ((PowerSeries.X : PowerSeries ℤ) ^ c)
    (PowerSeries.pentagonalSeries ℤ)
  have hconv : S.coeff k = ∑ m ∈ Finset.range (k + 1),
      E.coeff m * ((n + (k - m) - 1).choose (k - m) : ℤ) := by
    have hcp : S.coeff k = ((PowerSeries.invOneSubPow ℤ n).val * E).coeff k := by
      rw [hS_eq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp2 : p.2 ≤ k := by have := Finset.mem_antidiagonal.mp hp; omega
      exact congrArg _ (coeff_prod_Icc_one_sub_X_pow_mul hc (hp2.trans hk))
    rw [hcp, mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m r ↦ E.coeff m * (PowerSeries.invOneSubPow ℤ n).val.coeff r) k]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact congrArg (E.coeff m * ·) (coeff_invOneSubPow_val (by omega : 1 ≤ n ∨ k - m = 0))
  rw [← hScoeff, hconv]
  have hc0 : c ≠ 0 := by omega
  let Sneg := (Finset.Icc 1 k).filter (fun j : ℕ ↦ c * pentagonal (j : ℤ) + c * j ≤ k)
  let Spos := (Finset.Icc 1 k).filter (fun j : ℕ ↦ c * pentagonal (j : ℤ) ≤ k)
  let Tneg := Sneg.image (fun j : ℕ ↦ -(j : ℤ))
  let Tpos := Spos.image (fun j : ℕ ↦ (j : ℤ))
  let T : Finset ℤ := insert 0 (Tneg ∪ Tpos)
  let g : ℕ → ℤ := fun m ↦ E.coeff m * ((n + (k - m) - 1).choose (k - m) : ℤ)
  have hE_pent : ∀ t : ℤ, E.coeff (c * pentagonal t) = (Int.negOnePow t : ℤ) := fun t ↦ by
    dsimp only [E]; rw [PowerSeries.coeff_subst_X_pow hc0,
      ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right c _) h),
      Nat.mul_div_cancel_left _ hc, PowerSeries.coeff_pentagonalSeries_pentagonal]; rfl
  have hE_zero : ∀ m : ℕ, m ∉ T.image (fun t ↦ c * pentagonal t) → m ≤ k → E.coeff m = 0 := by
    intro m hm hmk; dsimp only [E]; rw [PowerSeries.coeff_subst_X_pow hc0]
    split_ifs with hdvd
    · by_cases hrange : m / c ∈ Set.range pentagonal
      · obtain ⟨t, ht⟩ := hrange
        have hmul_eq : c * pentagonal t = m := by rw [ht, Nat.mul_div_cancel' hdvd]
        have hle : c * pentagonal t ≤ k := hmul_eq ▸ hmk
        have hpent_le : pentagonal t ≤ k := (Nat.le_mul_of_pos_left _ hc).trans hle
        have ht_mem : t ∈ T := by
          rcases lt_trichotomy t 0 with ht0 | rfl | ht0
          · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ?_))
            obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -t)
            have ht_eq : t = -(j : ℤ) := by omega
            have hj_le := natCast_le_pentagonal j; have hp := pentagonal_neg_natCast j
            rw [ht_eq, hp, mul_add] at hle; rw [ht_eq, hp] at hpent_le
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩,
              ht_eq.symm⟩
          · exact Finset.mem_insert_self 0 _
          · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
            obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le ht0.le
            have hj_le := natCast_le_pentagonal j
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩, rfl⟩
        exact absurd (Finset.mem_image.mpr ⟨t, ht_mem, hmul_eq⟩) hm
      · simp [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hrange]
    · rfl
  have hT_le : ∀ t ∈ T, c * pentagonal t ≤ k := fun t ht ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Tneg, Tpos, Sneg, Spos] at ht
    rcases ht with rfl | ⟨j, ⟨_, hle⟩, rfl⟩ | ⟨j, ⟨_, hle⟩, rfl⟩
    · simp [pentagonal_zero]
    · rwa [pentagonal_neg_natCast, mul_add]
    · exact hle
  have hsum_img : ∑ m ∈ Finset.range (k + 1), g m =
      ∑ m ∈ T.image (fun t ↦ c * pentagonal t), g m := (Finset.sum_subset
    (fun m hm ↦ let ⟨t, ht, h⟩ := Finset.mem_image.mp hm
      Finset.mem_range.mpr (Nat.lt_succ_of_le (h ▸ hT_le t ht)))
    fun m hm hnot ↦ by
      simp [g, hE_zero m hnot (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))])|>.symm
  have h0_not : (0 : ℤ) ∉ Tneg ∪ Tpos := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
      Tneg, Tpos, Sneg, Spos]
    rintro (⟨j, ⟨⟨_, _⟩, _⟩, hj0⟩ | ⟨j, ⟨⟨_, _⟩, _⟩, hj0⟩) <;> omega
  have hdisj : Disjoint Tneg Tpos := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Tneg, Tpos, Sneg, Spos] at h1 h2
    rcases h1 with ⟨j₁, _, rfl⟩; rcases h2 with ⟨j₂, _, hj⟩; omega
  change (∑ m ∈ Finset.range (k + 1), g m) = _
  rw [hsum_img, Finset.sum_image (fun _ _ _ _ h ↦ pentagonal_injective (Nat.mul_left_cancel hc h)),
    Finset.sum_insert h0_not, Finset.sum_union hdisj]
  have h0 : g (c * pentagonal 0) = ((n + k - 1).choose k : ℤ) := by
    dsimp only [g]; rw [hE_pent 0, pentagonal_zero]; simp
  have hneg : ∑ t ∈ Tneg, g (c * pentagonal t) =
      ∑ j ∈ Sneg, (-1 : ℤ) ^ j * ((n + k - c * pentagonal (j : ℤ) - c * j - 1).choose
        (k - c * pentagonal (j : ℤ) - c * j) : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : c * pentagonal (j : ℤ) + c * j ≤ k := (Finset.mem_filter.mp hj).2
    dsimp only [g]; rw [hE_pent (-(j : ℤ)), Int.negOnePow_neg, coe_negOnePow_natCast,
      pentagonal_neg_natCast, mul_add,
      show n + (k - (c * pentagonal (j : ℤ) + c * j)) - 1 =
        n + k - c * pentagonal (j : ℤ) - c * j - 1 by omega,
      show k - (c * pentagonal (j : ℤ) + c * j) = k - c * pentagonal (j : ℤ) - c * j by omega]
  have hpos : ∑ t ∈ Tpos, g (c * pentagonal t) =
      ∑ j ∈ Spos, (-1 : ℤ) ^ j * ((n + k - c * pentagonal (j : ℤ) - 1).choose
        (k - c * pentagonal (j : ℤ)) : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : c * pentagonal (j : ℤ) ≤ k := (Finset.mem_filter.mp hj).2
    dsimp only [g]; rw [hE_pent (j : ℤ), coe_negOnePow_natCast,
      show n + (k - c * pentagonal (j : ℤ)) - 1 = n + k - c * pentagonal (j : ℤ) - 1 by omega]
  rw [h0, hneg, hpos, add_assoc]

end KnuthNetto

section TotalColoredInversions

/-- `totalColoredInv c 0 = 0`. -/
@[simp, grind =] theorem totalColoredInv_zero (c : ℕ) : totalColoredInv c 0 = 0 := by
  rw [totalColoredInv_def]; exact Finset.sum_eq_zero fun σ _ ↦ coloredInv_zero σ

/-- Initial condition $I_{c, 1} = \binom{c}{2}$ for all `c : ℕ`. -/
theorem totalColoredInv_one (c : ℕ) : totalColoredInv c 1 = c.choose 2 := by
  rw [totalColoredInv_def]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hu : (Finset.univ : Finset (ColoredPerm 0 1)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun σ _ ↦ Fin.elim0 (σ.col 0)
    rw [hu, Finset.sum_empty]; rfl
  · let e : ColoredPerm c 1 ≃ Fin c :=
      { toFun := fun σ ↦ σ.col 0, invFun := fun r ↦ ⟨1, fun _ ↦ r⟩
        left_inv := fun σ ↦ ColoredPerm.ext (Subsingleton.elim _ _)
          (funext fun i ↦ by rw [Subsingleton.elim i 0])
        right_inv := fun _ ↦ rfl }
    have hval : ∀ σ : ColoredPerm c 1, σ.coloredInv = (e σ).val := fun σ ↦ by
      rw [coloredInv_def, invCount_one, colorSum_def]
      have h3 : (Finset.univ.filter fun p : Fin 1 × Fin 1 ↦
          p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ⟨i, j⟩ _ ⟨hij, _⟩ ↦
          absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _))
      simp [h3, e]
    simp_rw [hval]
    rw [e.sum_comp (fun r : Fin c ↦ r.val), Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) c,
      Finset.sum_range_id, Nat.choose_two_right]

/-- Expresses `totalColoredInv c n` as the sum of entry sums over `ColoredLehmerCode c n`. -/
theorem totalColoredInv_eq_sum_coloredLehmerCode (c n : ℕ) :
    totalColoredInv c n = ∑ ℓ : ColoredLehmerCode c n, ∑ i : Fin n, ℓ.1 i := by
  rw [totalColoredInv_def, ← (coloredPermEquivColoredLehmerCode c n).symm.sum_comp
    (fun σ : ColoredPerm c n ↦ σ.coloredInv)]
  exact Finset.sum_congr rfl fun ℓ _ ↦ coloredInv_coloredPermEquivColoredLehmerCode_symm c n ℓ

/-- Step recurrence for `2 * totalColoredInv c (n + 1)` via `coloredLehmerCodeSuccEquiv`. -/
theorem totalColoredInv_succ_eq (c n : ℕ) :
    2 * totalColoredInv c (n + 1) =
      c ^ (n + 1) * (n + 1).factorial * (c * (n + 1) - 1) +
        2 * c * (n + 1) * totalColoredInv c n := by
  rw [totalColoredInv_eq_sum_coloredLehmerCode, ← (coloredLehmerCodeSuccEquiv c n).symm.sum_comp
    (fun ℓ : ColoredLehmerCode c (n + 1) ↦ ∑ i : Fin (n + 1), ℓ.1 i), Fintype.sum_prod_type]
  have hsum : ∀ w : Fin (c * (n + 1)),
      ∑ ℓ : ColoredLehmerCode c n,
        ∑ i : Fin (n + 1), ((coloredLehmerCodeSuccEquiv c n).symm (w, ℓ)).1 i =
        totalColoredInv c n + c ^ n * n.factorial * w.val := fun w ↦ by
    simp_rw [sum_coloredLehmerCodeSuccEquiv_symm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, card_coloredLehmerCode, smul_eq_mul,
      ← totalColoredInv_eq_sum_coloredLehmerCode]
  simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) (c * (n + 1))]
  calc 2 * (c * (n + 1) * totalColoredInv c n +
        c ^ n * n.factorial * ∑ i ∈ Finset.range (c * (n + 1)), i)
      = 2 * c * (n + 1) * totalColoredInv c n +
          c ^ n * n.factorial * ((∑ i ∈ Finset.range (c * (n + 1)), i) * 2) := by ring
    _ = c ^ (n + 1) * (n + 1).factorial * (c * (n + 1) - 1) +
          2 * c * (n + 1) * totalColoredInv c n := by
        rw [Finset.sum_range_id_mul_two, pow_succ', Nat.factorial_succ]; ring

/-- Cleared recurrence relation for `totalColoredInv`: for `n ≥ 2`,
$2 I_{c, n} = c^n n! (c n - 1) + 2 c n I_{c, n - 1}$. -/
theorem totalColoredInv_recurrence (c : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    2 * totalColoredInv c n =
      c ^ n * n.factorial * (c * n - 1) + 2 * c * n * totalColoredInv c (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [Nat.add_sub_cancel]; exact totalColoredInv_succ_eq c m

/-- Rational recurrence relation for `totalColoredInv`: for `n ≥ 2`,
$I_{c, n} = c^n n! \frac{c n - 1}{2} + c n I_{c, n - 1}$. -/
theorem totalColoredInv_recurrence_rat (c : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (totalColoredInv c n : ℚ) =
      (c : ℚ) ^ n * (n.factorial : ℚ) * (((c : ℚ) * n - 1) / 2) +
        (c : ℚ) * n * (totalColoredInv c (n - 1) : ℚ) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hn0 : n ≠ 0 := by omega
    have h0 : totalColoredInv 0 n = 0 := by
      have h := totalColoredInv_recurrence 0 hn
      rw [zero_pow hn0] at h; simp only [zero_mul, mul_zero, zero_add] at h; omega
    simp [h0, zero_pow hn0]
  · have hcn : 1 ≤ c * n := Nat.succ_le_of_lt (Nat.mul_pos hc (by omega))
    have hz := congrArg (Nat.cast : ℕ → ℚ) (totalColoredInv_recurrence c hn)
    push_cast [Nat.cast_sub hcn] at hz; linarith

/-- Deletion-fiber proof of the step recurrence for `totalColoredInv` (`1 ≤ c`), capturing the
decomposition $G_{c, n+1} = \biguplus_p C_{c, p}$ and `coloredInv_insertMax`. -/
theorem totalColoredInv_succ_via_deletion {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    2 * totalColoredInv c (n + 1) =
      c ^ (n + 1) * (n + 1).factorial * (c * (n + 1) - 1) +
        2 * c * (n + 1) * totalColoredInv c n := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [totalColoredInv_def, ← disjiUnion_maxPosFiber (c' + 1) n, Finset.sum_disjiUnion]
  have hfib : ∀ p : Fin (n + 1), ∑ σ ∈ maxPosFiber (c' + 1) n p, σ.coloredInv =
      ∑ r : Fin (c' + 1), ∑ τ : ColoredPerm (c' + 1) n, (insertMax p r τ).coloredInv := fun p ↦ by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun σ _ ↦ (σ.maxCol, σ.extractMax)) (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ h₁ σ₂ h₂ heq ↦ (extractMaxEquiv (c' + 1) n).injective (by
        simp [(mem_maxPosFiber_iff (c' + 1) n p σ₁).mp h₁,
          (mem_maxPosFiber_iff (c' + 1) n p σ₂).mp h₂, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]))
      (fun ⟨r, τ⟩ _ ↦ ⟨insertMax p r τ, (mem_maxPosFiber_iff (c' + 1) n p _).mpr
        (maxPos_insertMax p r τ), by simp⟩)
      (fun σ hσ ↦ by
        have hleft : insertMax p σ.maxCol σ.extractMax = σ := by
          have := (extractMaxEquiv (c' + 1) n).symm_apply_apply σ
          rwa [extractMaxEquiv_apply, extractMaxEquiv_symm_apply,
            (mem_maxPosFiber_iff (c' + 1) n p σ).mp hσ] at this
        nth_rw 1 [← hleft])
  have hsplit_r : ∀ p : Fin (n + 1),
      ∑ r : Fin (c' + 1), ∑ τ : ColoredPerm (c' + 1) n, (insertMax p r τ).coloredInv =
        (totalColoredInv (c' + 1) n + (c' + 1) ^ n * n.factorial * (n - p.val)) +
          ∑ j : Fin c', (totalColoredInv (c' + 1) n +
            (c' + 1) ^ n * n.factorial * ((n - p.val) + (c' + 1) * p.val + (j.val + 1))) :=
    fun p ↦ by
    rw [Fin.sum_univ_succ]; congr 1
    · simp [coloredInv_insertMax, Finset.sum_add_distrib, totalColoredInv_def, card_eq]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : (j.succ : Fin (c' + 1)).val ≠ 0 := Nat.succ_ne_zero j.val
      simp_rw [coloredInv_insertMax, ite_eq_right_iff.mpr fun h ↦ absurd h hne, Fin.val_succ]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_eq, smul_eq_mul,
        totalColoredInv_def]
      ring
  simp_rw [hfib, hsplit_r]
  have hp_sum : ∑ p : Fin (n + 1), p.val = (n + 1).choose 2 := by
    rw [Fin.sum_univ_succ, Fin.val_zero, zero_add]; simp_rw [Fin.val_succ]; exact sum_fin_add_one n
  have hrev : ∑ p : Fin (n + 1), (n - p.val) = (n + 1).choose 2 := by
    rw [← hp_sum, ← Equiv.sum_comp (Fin.revPerm : Fin (n + 1) ≃ Fin (n + 1)) (fun p ↦ p.val)]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [Fin.val_rev]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum, hrev, hp_sum, sum_fin_add_one c']
  have hsimp : 2 * ((n + 1) * totalColoredInv (c' + 1) n +
        (c' + 1) ^ n * n.factorial * (n + 1).choose 2 +
      ((n + 1) * (c' * totalColoredInv (c' + 1) n) + (c' + 1) ^ n * n.factorial *
        (c' * (n + 1).choose 2 + c' * ((c' + 1) * (n + 1).choose 2) +
          (n + 1) * (c' + 1).choose 2))) =
      2 * (c' + 1) * (n + 1) * totalColoredInv (c' + 1) n + (c' + 1) ^ n * n.factorial *
        ((c' + 1) * (2 * (n + 1).choose 2) + c' * (c' + 1) * (2 * (n + 1).choose 2) +
          (n + 1) * (2 * (c' + 1).choose 2)) := by ring
  rw [hsimp, two_mul_choose_two_succ n, two_mul_choose_two_succ c', pow_succ', Nat.factorial_succ,
    show (c' + 1) * (n + 1) - 1 = c' * (n + 1) + n from Nat.sub_eq_of_eq_add (by ring)]
  ring

private lemma sum_coloredLehmerCode_coord {c : ℕ} (hc : 1 ≤ c) (n : ℕ) (i : Fin n) :
    2 * ∑ ℓ : ColoredLehmerCode c n, ℓ.1 i = c ^ n * n.factorial * (c * (i.val + 1) - 1) := by
  have hcomp : ∑ ℓ : ColoredLehmerCode c n, (revColoredLehmerEquiv c n hc ℓ).1 i =
      ∑ ℓ : ColoredLehmerCode c n, ℓ.1 i :=
    (revColoredLehmerEquiv c n hc).sum_comp (fun ℓ : ColoredLehmerCode c n ↦ ℓ.1 i)
  calc 2 * ∑ ℓ : ColoredLehmerCode c n, ℓ.1 i
      = ∑ ℓ : ColoredLehmerCode c n, ℓ.1 i +
          ∑ ℓ : ColoredLehmerCode c n, (revColoredLehmerEquiv c n hc ℓ).1 i := by rw [hcomp]; ring
    _ = ∑ ℓ : ColoredLehmerCode c n, (ℓ.1 i + (revColoredLehmerEquiv c n hc ℓ).1 i) :=
        Finset.sum_add_distrib.symm
    _ = ∑ _ℓ : ColoredLehmerCode c n, (c * (i.val + 1) - 1) := Finset.sum_congr rfl fun ℓ _ ↦ by
        have := ℓ.2 i; simp only [revColoredLehmerEquiv_apply_val]; omega
    _ = c ^ n * n.factorial * (c * (i.val + 1) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, card_coloredLehmerCode, smul_eq_mul]

private lemma sum_fin_pred_mul_add_one_eq {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    ∑ i : Fin n, (c * (i.val + 1) - 1) = c * (n + 1).choose 2 - n := by
  rw [sum_fin_pred_mul_add_one hc n, Nat.choose_succ_succ' n 1, Nat.choose_one_right, mul_add]
  have hsub : c * n = (c - 1) * n + n := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hc)]
  rw [show (1 + 1 : ℕ) = 2 from rfl] at *; omega

/-- Explicit formula `\eqref{eqIcn}` for total colored inversions:
$2 I_{c, n} = c^n n! \left(c \binom{n + 1}{2} - n\right)$, proved via component sums of
colored Lehmer codes. -/
theorem totalColoredInv_eq (c n : ℕ) :
    2 * totalColoredInv c n = c ^ n * n.factorial * (c * (n + 1).choose 2 - n) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [totalColoredInv_def]
      have hu : (Finset.univ : Finset (ColoredPerm 0 n)) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun σ _ ↦ Fin.elim0 (σ.col ⟨0, hn⟩)
      simp [hu, zero_pow hn.ne']
  · rw [totalColoredInv_eq_sum_coloredLehmerCode, Finset.sum_comm, Finset.mul_sum]
    simp_rw [sum_coloredLehmerCode_coord hc]
    rw [← Finset.mul_sum, sum_fin_pred_mul_add_one_eq hc n]

/-- Rational explicit formula `\eqref{eqIcn}`:
$I_{c, n} = \frac{c^n n!}{2} \left(c \binom{n + 1}{2} - n\right)$ for `1 ≤ c`. -/
theorem totalColoredInv_eq_rat {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    (totalColoredInv c n : ℚ) =
      (c : ℚ) ^ n * (n.factorial : ℚ) / 2 * ((c : ℚ) * ((n + 1).choose 2 : ℚ) - n) := by
  have hle : n ≤ c * (n + 1).choose 2 := (le_choose_two_succ n).trans (Nat.le_mul_of_pos_left _ hc)
  have hq := congrArg (Nat.cast : ℕ → ℚ) (totalColoredInv_eq c n)
  push_cast [Nat.cast_sub hle] at hq; linarith

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) :
    (∑ i ∈ s, f i).eval 1 = ∑ i ∈ s, (f i).eval 1 :=
  map_sum (Polynomial.evalRingHom (1 : ℕ)) f s

/-- Derivative at `q = 1` of the generating polynomial $\sum_{\sigma \in G_{c,n}}
q^{\mathrm{inv}_c(\sigma)}$ via the product rule applied to `sum_pow_coloredInv`. -/
theorem eval_derivative_sum_pow_coloredInv (c n : ℕ) :
    (Polynomial.derivative (∑ σ : ColoredPerm c n,
      (Polynomial.X : Polynomial ℕ) ^ σ.coloredInv)).eval 1 =
      ∑ i ∈ Finset.Icc 1 n, (∏ j ∈ (Finset.Icc 1 n).erase i, j * c) * (i * c).choose 2 := by
  rw [sum_pow_coloredInv (Polynomial.X : Polynomial ℕ) c n, Polynomial.derivative_prod_finset,
    poly_eval_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  have hq : ∀ m : ℕ, (QAnalogue.qInt (Polynomial.X : Polynomial ℕ) m).eval 1 = m := fun m ↦ by
    rw [QAnalogue.qInt_def, poly_eval_sum]; simp
  have hdq : ∀ m : ℕ,
      (Polynomial.derivative (QAnalogue.qInt (Polynomial.X : Polynomial ℕ) m)).eval 1 =
        m.choose 2 := fun m ↦ by
    rw [QAnalogue.qInt_def, map_sum, poly_eval_sum]
    simp_rw [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Nat.cast_id]
    rw [Finset.sum_range_id, Nat.choose_two_right]
  rw [hdq]
  exact congrArg (· * (i * c).choose 2) (Finset.prod_congr rfl fun j _ ↦ hq (j * c))

private lemma prod_Icc_id_eq_factorial (n : ℕ) : ∏ j ∈ Finset.Icc 1 n, j = n.factorial := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), ih, Nat.factorial_succ, mul_comm]

/-- Second proof of `\eqref{eqIcn}` via `eval_derivative_sum_pow_coloredInv`. -/
theorem totalColoredInv_eq_via_derivative (c n : ℕ) :
    2 * totalColoredInv c n = c ^ n * n.factorial * (c * (n + 1).choose 2 - n) := by
  have hderiv := eval_derivative_sum_pow_coloredInv c n
  have hlhs : (Polynomial.derivative (∑ σ : ColoredPerm c n,
      (Polynomial.X : Polynomial ℕ) ^ σ.coloredInv)).eval 1 = totalColoredInv c n := by
    rw [map_sum, poly_eval_sum, totalColoredInv_def]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Polynomial.derivative_X_pow]
  rw [hlhs] at hderiv
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [hderiv]; rcases Nat.eq_zero_or_pos n with rfl | hn <;> [simp; simp [zero_pow hn.ne']]
  · have hprod : ∏ j ∈ Finset.Icc 1 n, (j * c) = c ^ n * n.factorial := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
        prod_Icc_id_eq_factorial, mul_comm]
    rw [hderiv, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        2 * ((∏ j ∈ (Finset.Icc 1 n).erase i, j * c) * (i * c).choose 2) =
          c ^ n * n.factorial * (i * c - 1) := fun i hi ↦ by
      have h2ch : 2 * (i * c).choose 2 = (i * c) * (i * c - 1) := by
        rw [Nat.choose_two_right, mul_comm 2,
          Nat.div_mul_cancel (Nat.even_mul_pred_self (i * c)).two_dvd]
      calc 2 * ((∏ j ∈ (Finset.Icc 1 n).erase i, j * c) * (i * c).choose 2)
          = (∏ j ∈ (Finset.Icc 1 n).erase i, j * c) * (2 * (i * c).choose 2) := by ring
        _ = ((i * c) * ∏ j ∈ (Finset.Icc 1 n).erase i, j * c) * (i * c - 1) := by
            rw [h2ch]; ring
        _ = c ^ n * n.factorial * (i * c - 1) := by
            rw [Finset.mul_prod_erase (Finset.Icc 1 n) (fun j ↦ j * c) hi, hprod]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hIcc_sum : ∑ i ∈ Finset.Icc 1 n, (i * c - 1) = ∑ i : Fin n, (c * (i.val + 1) - 1) :=
      Finset.sum_bij (fun i hi ↦ ⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb heq ↦ by
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb
          have := congrArg Fin.val heq; dsimp only at this; omega)
        (fun j _ ↦ ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩, Fin.ext (by simp)⟩)
        (fun i hi ↦ by rw [Fin.val_mk, Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1, mul_comm])
    rw [hIcc_sum, sum_fin_pred_mul_add_one_eq hc n]

/-- Cleared-denominator integer ratio identity for `totalColoredInv`, valid for all `c : ℕ` and
`2 ≤ n`: $(n - 1)(c n - 2) I_{c, n} = c n^2 (c n + c - 2) I_{c, n - 1}$. -/
theorem totalColoredInv_ratio_int (c : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℤ) - 1) * ((c : ℤ) * n - 2) * (totalColoredInv c n : ℤ) =
      (c : ℤ) * (n : ℤ) ^ 2 * ((c : ℤ) * n + c - 2) * (totalColoredInv c (n - 1) : ℤ) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have h1 := totalColoredInv_eq 0 n; have h2 := totalColoredInv_eq 0 (n - 1)
    rw [zero_pow (by omega), zero_mul, zero_mul] at h1
    rw [zero_pow (by omega), zero_mul, zero_mul] at h2
    simp [show totalColoredInv 0 n = 0 by omega, show totalColoredInv 0 (n - 1) = 0 by omega]
  · have hn1 : 1 ≤ n := by omega
    have hqn := totalColoredInv_eq_rat hc n; have hqm := totalColoredInv_eq_rat hc (n - 1)
    rw [Nat.sub_add_cancel hn1] at hqm; push_cast [Nat.cast_sub hn1] at hqm
    have hcn_q : ((n + 1).choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
      have := congrArg (Nat.cast : ℕ → ℚ) (two_mul_choose_two_succ n)
      push_cast at this; linarith
    have hcm_q : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
      have := congrArg (Nat.cast : ℕ → ℚ)
        (by rw [← Nat.sub_add_cancel hn1]; exact two_mul_choose_two_succ (n - 1) :
          2 * n.choose 2 = (n - 1) * n)
      push_cast [Nat.cast_sub hn1] at this; linarith
    have hpow : (c : ℚ) ^ n = (c : ℚ) * (c : ℚ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hfac : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
      push_cast [Nat.cast_sub hn1]; ring
    have hq : (((n : ℤ) - 1) * ((c : ℤ) * n - 2) * (totalColoredInv c n : ℤ) : ℚ) =
        (((c : ℤ) * (n : ℤ) ^ 2 * ((c : ℤ) * n + c - 2) *
          (totalColoredInv c (n - 1) : ℤ)) : ℚ) := by
      push_cast [Nat.cast_sub hn1]; rw [hqn, hqm, hcn_q, hcm_q, hpow, hfac]; ring
    exact_mod_cast hq

/-- Guarded rational ratio identity for `totalColoredInv`: for `2 ≤ n` and `2 < c * n`,
$I_{c, n} = \frac{c n^2 (c n + c - 2)}{(n - 1)(c n - 2)} I_{c, n - 1}$. -/
theorem totalColoredInv_ratio_rat {c n : ℕ} (hn : 2 ≤ n) (hcn : 2 < c * n) :
    (totalColoredInv c n : ℚ) =
      ((c : ℚ) * (n : ℚ) ^ 2 * ((c : ℚ) * n + c - 2)) /
        (((n : ℚ) - 1) * ((c : ℚ) * n - 2)) * (totalColoredInv c (n - 1) : ℚ) := by
  have hz := congrArg (Int.cast : ℤ → ℚ) (totalColoredInv_ratio_int c hn)
  push_cast at hz
  have hn_q : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hcn_q : (2 : ℚ) < (c : ℚ) * n := by exact_mod_cast hcn
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (by linarith) (by linarith))]
  linarith

/-- Counterexample at `(c, n) = (1, 2)` showing the denominator `(n - 1)(c n - 2)` vanishes while
$I_{1,1} = 0$ and $I_{1,2} = 1$. -/
theorem totalColoredInv_ratio_counterexample_one_two :
    totalColoredInv 1 1 = 0 ∧ totalColoredInv 1 2 = 1 ∧
      ((2 : ℤ) - 1) * (1 * 2 - 2) = 0 := by
  refine ⟨by rw [totalColoredInv_one]; decide, ?_, by decide⟩
  have h := totalColoredInv_eq 1 2; norm_num at h; omega

end TotalColoredInversions

end ColoredPerm

end Papers.arxiv_2505_01550
